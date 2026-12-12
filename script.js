"use strict";

/* ============================================================================
 * 1142918HW07 - Othello EDM Edition (60FPS GPU + Web Worker AI)
 * 電腦後手（白子）AI 移入背景 Web Worker 執行，徹底消除落子與思考時畫面停頓
 * ============================================================================ */

const BLACK = 1; // 玩家（先手）
const WHITE = 2; // 電腦（後手）

// ==================== 1. 完全自給自足的 Bitboard 與宗師 AI 引擎工廠 ====================
// （此函式同時供主執行緒使用規則運算，並以字串方式載入 Web Worker 背景執行搜尋）
function createOthelloEngine(withSearchTables) {
    const MASK64            = 0xFFFFFFFFFFFFFFFFn;
    const NOT_A_FILE        = 0xFEFEFEFEFEFEFEFEn;
    const NOT_H_FILE        = 0x7F7F7F7F7F7F7F7Fn;
    const INNER_COLS        = 0x7E7E7E7E7E7E7E7En;
    const CORNERS_MASK      = 0x8100000000000081n;

    const MASK_A_SQUARES    = 0x2400810000810024n;
    const MASK_B_SQUARES    = 0x1800008181000018n;
    const MASK_D_SQUARES    = 0x0024420000422400n;
    const MASK_E_SQUARES    = 0x0018004242001800n;
    const MASK_SWEET_CORNER = 0x0000240000240000n;
    const MASK_SWEET_EDGE   = 0x0000182424180000n;
    const MASK_CENTER_4     = 0x0000001818000000n;

    const BIT = Array.from({ length: 64 }, (_, i) => 1n << BigInt(i));

    const QuadrantMasks = Array.from({ length: 64 }, (_, sq) => {
        const r = sq >> 3;
        const c = sq & 7;
        if (r < 4 && c < 4) return 0x000000000F0F0F0Fn;
        if (r < 4 && c >= 4) return 0x00000000F0F0F0F0n;
        if (r >= 4 && c < 4) return 0x0F0F0F0F00000000n;
        return 0xF0F0F0F000000000n;
    });

    const SquarePriority = new Int32Array([
        120, -30,  25,  10,  10,  25, -30, 120,
        -30, -75,  -8,  -5,  -5,  -8, -75, -30,
         25,  -8,  18,   4,   4,  18,  -8,  25,
         10,  -5,   4,   2,   2,   4,  -5,  10,
         10,  -5,   4,   2,   2,   4,  -5,  10,
         25,  -8,  18,   4,   4,  18,  -8,  25,
        -30, -75,  -8,  -5,  -5,  -8, -75, -30,
        120, -30,  25,  10,  10,  25, -30, 120
    ]);

    const TT_SIZE  = 1 << 18;
    const TT_MASK  = BigInt(TT_SIZE - 1);
    const TT_EMPTY = 0;
    const TT_EXACT = 1;
    const TT_LOWER = 2;
    const TT_UPPER = 3;

    const ttP          = withSearchTables ? new BigUint64Array(TT_SIZE) : null;
    const ttO          = withSearchTables ? new BigUint64Array(TT_SIZE) : null;
    const ttScore      = withSearchTables ? new Int32Array(TT_SIZE) : null;
    const ttDepth      = withSearchTables ? new Uint8Array(TT_SIZE) : null;
    const ttFlag       = withSearchTables ? new Uint8Array(TT_SIZE) : null;
    const ttBestMove   = withSearchTables ? new Uint8Array(TT_SIZE) : null;
    const ttGeneration = withSearchTables ? new Uint8Array(TT_SIZE) : null;
    let currentGeneration = 1;

    const moveBuffer   = withSearchTables ? Array.from({ length: 68 }, () => new Int32Array(36)) : null;
    const scoreBuffer  = withSearchTables ? Array.from({ length: 68 }, () => new Int32Array(36)) : null;
    const historyTable = withSearchTables ? [new Int32Array(64), new Int32Array(64)] : null;

    let nodesVisited    = 0;
    let searchStartTime = 0;
    let timeLimitMs     = 950;
    let abortSearch     = false;

    const ENDGAME_SOLVE_THRESHOLD = 14;

    function popCount32(v) {
        v = v - ((v >>> 1) & 0x55555555);
        v = (v & 0x33333333) + ((v >>> 2) & 0x33333333);
        return (((v + (v >>> 4)) & 0x0F0F0F0F) * 0x01010101) >>> 24;
    }

    function popCount(x) {
        return popCount32(Number(x & 0xFFFFFFFFn)) + popCount32(Number(x >> 32n));
    }

    function trailingZeroCount(x) {
        if (x === 0n) return 64;
        const lo = Number(x & 0xFFFFFFFFn);
        if (lo !== 0) return 31 - Math.clz32(lo & -lo);
        const hi = Number(x >> 32n);
        return 32 + (31 - Math.clz32(hi & -hi));
    }

    function getMoves(P, O) {
        const mask = O & INNER_COLS;
        let moves = 0n;
        let f;

        f = mask & (P << 1n); f |= mask & (f << 1n); f |= mask & (f << 1n); f |= mask & (f << 1n); f |= mask & (f << 1n); f |= mask & (f << 1n);
        moves |= f << 1n;
        f = mask & (P >> 1n); f |= mask & (f >> 1n); f |= mask & (f >> 1n); f |= mask & (f >> 1n); f |= mask & (f >> 1n); f |= mask & (f >> 1n);
        moves |= f >> 1n;

        f = O & (P << 8n); f |= O & (f << 8n); f |= O & (f << 8n); f |= O & (f << 8n); f |= O & (f << 8n); f |= O & (f << 8n);
        moves |= f << 8n;
        f = O & (P >> 8n); f |= O & (f >> 8n); f |= O & (f >> 8n); f |= O & (f >> 8n); f |= O & (f >> 8n); f |= O & (f >> 8n);
        moves |= f >> 8n;

        f = mask & (P << 9n); f |= mask & (f << 9n); f |= mask & (f << 9n); f |= mask & (f << 9n); f |= mask & (f << 9n); f |= mask & (f << 9n);
        moves |= f << 9n;
        f = mask & (P >> 9n); f |= mask & (f >> 9n); f |= mask & (f >> 9n); f |= mask & (f >> 9n); f |= mask & (f >> 9n); f |= mask & (f >> 9n);
        moves |= f >> 9n;

        f = mask & (P << 7n); f |= mask & (f << 7n); f |= mask & (f << 7n); f |= mask & (f << 7n); f |= mask & (f << 7n); f |= mask & (f << 7n);
        moves |= f << 7n;
        f = mask & (P >> 7n); f |= mask & (f >> 7n); f |= mask & (f >> 7n); f |= mask & (f >> 7n); f |= mask & (f >> 7n); f |= mask & (f >> 7n);
        moves |= f >> 7n;

        return moves & (MASK64 ^ (P | O));
    }

    function getFlipped(P, O, sq) {
        const moveBit = BIT[sq];
        if (((P | O) & moveBit) !== 0n) return 0n;

        const mask = O & INNER_COLS;
        let flipped = 0n;
        let f;

        f = mask & (moveBit << 1n); f |= mask & (f << 1n); f |= mask & (f << 1n); f |= mask & (f << 1n); f |= mask & (f << 1n); f |= mask & (f << 1n);
        if (((f << 1n) & P) !== 0n) flipped |= f;

        f = mask & (moveBit >> 1n); f |= mask & (f >> 1n); f |= mask & (f >> 1n); f |= mask & (f >> 1n); f |= mask & (f >> 1n); f |= mask & (f >> 1n);
        if (((f >> 1n) & P) !== 0n) flipped |= f;

        f = O & (moveBit << 8n); f |= O & (f << 8n); f |= O & (f << 8n); f |= O & (f << 8n); f |= O & (f << 8n); f |= O & (f << 8n);
        if (((f << 8n) & P) !== 0n) flipped |= f;

        f = O & (moveBit >> 8n); f |= O & (f >> 8n); f |= O & (f >> 8n); f |= O & (f >> 8n); f |= O & (f >> 8n); f |= O & (f >> 8n);
        if (((f >> 8n) & P) !== 0n) flipped |= f;

        f = mask & (moveBit << 9n); f |= mask & (f << 9n); f |= mask & (f << 9n); f |= mask & (f << 9n); f |= mask & (f << 9n); f |= mask & (f << 9n);
        if (((f << 9n) & P) !== 0n) flipped |= f;

        f = mask & (moveBit >> 9n); f |= mask & (f >> 9n); f |= mask & (f >> 9n); f |= mask & (f >> 9n); f |= mask & (f >> 9n); f |= mask & (f >> 9n);
        if (((f >> 9n) & P) !== 0n) flipped |= f;

        f = mask & (moveBit << 7n); f |= mask & (f << 7n); f |= mask & (f << 7n); f |= mask & (f << 7n); f |= mask & (f << 7n); f |= mask & (f << 7n);
        if (((f << 7n) & P) !== 0n) flipped |= f;

        f = mask & (moveBit >> 7n); f |= mask & (f >> 7n); f |= mask & (f >> 7n); f |= mask & (f >> 7n); f |= mask & (f >> 7n); f |= mask & (f >> 7n);
        if (((f >> 7n) & P) !== 0n) flipped |= f;

        return flipped;
    }

    function getEmptyNeighbors(discs, empty) {
        const n = ((discs & NOT_A_FILE) >> 1n) | ((discs & NOT_H_FILE) << 1n)
                | (discs >> 8n) | (discs << 8n)
                | ((discs & NOT_A_FILE) >> 9n) | ((discs & NOT_H_FILE) << 9n)
                | ((discs & NOT_A_FILE) << 7n) | ((discs & NOT_H_FILE) >> 7n);
        return n & empty;
    }

    function hashBoardIndex(P, O) {
        let h = ((P * 0x9E3779B97F4A7C15n) ^ (O * 0xBF58476D1CE4E5B9n)) & MASK64;
        h = ((h ^ (h >> 30n)) * 0xBF58476D1CE4E5B9n) & MASK64;
        h = ((h ^ (h >> 27n)) * 0x94D049BB133111EBn) & MASK64;
        return Number((h ^ (h >> 31n)) & TT_MASK);
    }

    function getAdvantageLabel(aiScore, isEndgameExact) {
        if (isEndgameExact) {
            if (aiScore > 0) return "目前電腦優勢";
            if (aiScore < 0) return "目前玩家優勢";
            return "目前雙方均勢";
        }
        if (aiScore > 80) return "目前電腦優勢";
        if (aiScore < -80) return "目前玩家優勢";
        return "目前雙方均勢";
    }

    function evaluateTerminal(P, O) {
        const myCount = popCount(P);
        const oppCount = popCount(O);
        const diff = myCount - oppCount;
        const empties = 64 - (myCount + oppCount);
        if (diff > 0) return diff + empties;
        if (diff < 0) return diff - empties;
        return 0;
    }

    function evaluateCornerNeighborhood(P, O, cornerSq, c1Sq, c2Sq, xSq) {
        let score = 0;
        if ((P & BIT[cornerSq]) !== 0n) {
            score += 950;
            if ((P & BIT[c1Sq]) !== 0n) score += 90;
            if ((P & BIT[c2Sq]) !== 0n) score += 90;
            if ((P & BIT[xSq]) !== 0n) score += 50;
        } else if ((O & BIT[cornerSq]) !== 0n) {
            score -= 950;
            if ((O & BIT[c1Sq]) !== 0n) score -= 90;
            if ((O & BIT[c2Sq]) !== 0n) score -= 90;
            if ((O & BIT[xSq]) !== 0n) score -= 50;
        } else {
            if ((P & BIT[xSq]) !== 0n) score -= 440;
            else if ((O & BIT[xSq]) !== 0n) score += 440;
            if ((P & BIT[c1Sq]) !== 0n) score -= 190;
            else if ((O & BIT[c1Sq]) !== 0n) score += 190;
            if ((P & BIT[c2Sq]) !== 0n) score -= 190;
            else if ((O & BIT[c2Sq]) !== 0n) score += 190;
        }
        return score;
    }

    function computeStableMask(P, occupied) {
        let stable = 0n;
        if ((occupied & 0x00000000000000FFn) === 0x00000000000000FFn) stable |= (P & 0x00000000000000FFn);
        if ((occupied & 0xFF00000000000000n) === 0xFF00000000000000n) stable |= (P & 0xFF00000000000000n);
        if ((occupied & 0x0101010101010101n) === 0x0101010101010101n) stable |= (P & 0x0101010101010101n);
        if ((occupied & 0x8080808080808080n) === 0x8080808080808080n) stable |= (P & 0x8080808080808080n);

        if ((P & BIT[0]) !== 0n) {
            for (let c = 0; c < 8 && (P & BIT[c]) !== 0n; c++) stable |= BIT[c];
            for (let r = 0; r < 8 && (P & BIT[r * 8]) !== 0n; r++) stable |= BIT[r * 8];
        }
        if ((P & BIT[7]) !== 0n) {
            for (let c = 7; c >= 0 && (P & BIT[c]) !== 0n; c--) stable |= BIT[c];
            for (let r = 0; r < 8 && (P & BIT[r * 8 + 7]) !== 0n; r++) stable |= BIT[r * 8 + 7];
        }
        if ((P & BIT[56]) !== 0n) {
            for (let c = 0; c < 8 && (P & BIT[56 + c]) !== 0n; c++) stable |= BIT[56 + c];
            for (let r = 7; r >= 0 && (P & BIT[r * 8]) !== 0n; r--) stable |= BIT[r * 8];
        }
        if ((P & BIT[63]) !== 0n) {
            for (let c = 7; c >= 0 && (P & BIT[56 + c]) !== 0n; c--) stable |= BIT[56 + c];
            for (let r = 7; r >= 0 && (P & BIT[r * 8 + 7]) !== 0n; r--) stable |= BIT[r * 8 + 7];
        }
        return stable;
    }

    function evaluateMidgame(P, O) {
        const occupied = P | O;
        const empty = MASK64 ^ occupied;
        const totalDiscs = popCount(occupied);

        if (P === 0n) return -900000;
        if (O === 0n) return 900000;

        const posScore =
              30 * (popCount(P & MASK_A_SQUARES) - popCount(O & MASK_A_SQUARES))
            + 18 * (popCount(P & MASK_B_SQUARES) - popCount(O & MASK_B_SQUARES))
            - 12 * (popCount(P & MASK_D_SQUARES) - popCount(O & MASK_D_SQUARES))
            -  8 * (popCount(P & MASK_E_SQUARES) - popCount(O & MASK_E_SQUARES))
            + 22 * (popCount(P & MASK_SWEET_CORNER) - popCount(O & MASK_SWEET_CORNER))
            +  8 * (popCount(P & MASK_SWEET_EDGE) - popCount(O & MASK_SWEET_EDGE))
            +  5 * (popCount(P & MASK_CENTER_4) - popCount(O & MASK_CENTER_4));

        const cornerScore = evaluateCornerNeighborhood(P, O, 0, 1, 8, 9)
                          + evaluateCornerNeighborhood(P, O, 7, 6, 15, 14)
                          + evaluateCornerNeighborhood(P, O, 56, 57, 48, 49)
                          + evaluateCornerNeighborhood(P, O, 63, 62, 55, 54);

        const myMoves = getMoves(P, O);
        const oppMoves = getMoves(O, P);
        const myMob = popCount(myMoves);
        const oppMob = popCount(oppMoves);

        let mobilityScore = (myMob - oppMob) * 58
                          + (((140 * (myMob - oppMob)) / (myMob + oppMob + 2)) | 0);
        if (oppMob === 0 && myMob > 0) mobilityScore += 420;
        else if (myMob === 0 && oppMob > 0) mobilityScore -= 420;

        const tacticalCornerScore = popCount(myMoves & CORNERS_MASK) * 520 - popCount(oppMoves & CORNERS_MASK) * 340;

        const myPotMob = popCount(getEmptyNeighbors(O, empty));
        const oppPotMob = popCount(getEmptyNeighbors(P, empty));
        const potMobilityScore = (myPotMob - oppPotMob) * 24
                               + (((80 * (myPotMob - oppPotMob)) / (myPotMob + oppPotMob + 2)) | 0);

        const stabilityScore = (popCount(computeStableMask(P, occupied)) - popCount(computeStableMask(O, occupied))) * 145;
        const discWeight = (totalDiscs < 36) ? -6 : ((totalDiscs < 46) ? 8 : 30);
        const discScore = (popCount(P) - popCount(O)) * discWeight;
        const parityScore = ((64 - totalDiscs) & 1) === 1 ? 18 : -18;

        return posScore + cornerScore + mobilityScore + tacticalCornerScore
             + potMobilityScore + stabilityScore + discScore + parityScore;
    }

    function storeTT(P, O, score, depth, flag, bestMove) {
        const idx = hashBoardIndex(P, O);
        if (ttGeneration[idx] !== currentGeneration || ttDepth[idx] <= depth) {
            ttP[idx] = P;
            ttO[idx] = O;
            ttScore[idx] = score;
            ttDepth[idx] = depth;
            ttFlag[idx] = flag;
            ttBestMove[idx] = bestMove;
            ttGeneration[idx] = currentGeneration;
        }
    }

    function generateOrderedMovesMidgame(P, O, ply, ttMove) {
        let movesMask = getMoves(P, O);
        if (movesMask === 0n) return 0;

        let count = 0;
        const side = popCount(P | O) & 1;
        const movesArr = moveBuffer[ply];
        const scoresArr = scoreBuffer[ply];

        while (movesMask !== 0n) {
            const sq = trailingZeroCount(movesMask);
            movesMask &= movesMask - 1n;

            let priority;
            if (sq === ttMove) {
                priority = 1000000;
            } else {
                const flipped = getFlipped(P, O, sq);
                const oppMoves = getMoves(O ^ flipped, P | BIT[sq] | flipped);
                priority = SquarePriority[sq] * 16
                         - popCount(oppMoves) * 32
                         - popCount(oppMoves & CORNERS_MASK) * 2500
                         + (historyTable[side][sq] >> 3);
            }

            let j = count - 1;
            while (j >= 0 && scoresArr[j] < priority) {
                movesArr[j + 1] = movesArr[j];
                scoresArr[j + 1] = scoresArr[j];
                j--;
            }
            movesArr[j + 1] = sq;
            scoresArr[j + 1] = priority;
            count++;
        }
        return count;
    }

    function pvsMidgame(P, O, depth, alpha, beta, ply) {
        nodesVisited++;
        if ((nodesVisited & 1023) === 0 && (performance.now() - searchStartTime) >= timeLimitMs) {
            abortSearch = true;
            return 0;
        }
        if (depth <= 0) return evaluateMidgame(P, O);

        const origAlpha = alpha;
        let ttMove = -1;
        const ttIdx = hashBoardIndex(P, O);
        if (ttFlag[ttIdx] !== TT_EMPTY && ttP[ttIdx] === P && ttO[ttIdx] === O) {
            ttMove = ttBestMove[ttIdx];
            if (ttDepth[ttIdx] >= depth && ttGeneration[ttIdx] === currentGeneration) {
                const flag = ttFlag[ttIdx];
                const score = ttScore[ttIdx];
                if (flag === TT_EXACT) return score;
                if (flag === TT_LOWER && score > alpha) alpha = score;
                else if (flag === TT_UPPER && score < beta) beta = score;
                if (alpha >= beta) return score;
            }
        }

        const count = generateOrderedMovesMidgame(P, O, ply, ttMove);
        if (count === 0) {
            if (getMoves(O, P) === 0n) return evaluateTerminal(P, O) * 10000;
            return -pvsMidgame(O, P, depth, -beta, -alpha, ply + 1);
        }

        let bestScore = -10000000;
        let bestMove = moveBuffer[ply][0];

        for (let i = 0; i < count; i++) {
            const sq = moveBuffer[ply][i];
            const flipped = getFlipped(P, O, sq);
            const nextP = P | BIT[sq] | flipped;
            const nextO = O ^ flipped;

            let score = (i === 0)
                ? -pvsMidgame(nextO, nextP, depth - 1, -beta, -alpha, ply + 1)
                : -pvsMidgame(nextO, nextP, depth - 1, -alpha - 1, -alpha, ply + 1);

            if (i > 0 && score > alpha && score < beta && !abortSearch) {
                score = -pvsMidgame(nextO, nextP, depth - 1, -beta, -alpha, ply + 1);
            }
            if (abortSearch) return 0;

            if (score > bestScore) { bestScore = score; bestMove = sq; }
            if (score > alpha) {
                alpha = score;
                if (alpha >= beta) {
                    historyTable[popCount(P | O) & 1][sq] += depth * depth;
                    break;
                }
            }
        }

        const flag = (bestScore <= origAlpha) ? TT_UPPER : ((bestScore >= beta) ? TT_LOWER : TT_EXACT);
        storeTT(P, O, bestScore, depth, flag, bestMove);
        return bestScore;
    }

    function searchRootMidgame(P, O, depth, preferredMove) {
        const count = generateOrderedMovesMidgame(P, O, 0, preferredMove);
        let bestMove = moveBuffer[0][0];
        let bestScore = -10000000;
        let alpha = -10000000;
        const beta = 10000000;

        for (let i = 0; i < count; i++) {
            const sq = moveBuffer[0][i];
            const flipped = getFlipped(P, O, sq);
            const nextP = P | BIT[sq] | flipped;
            const nextO = O ^ flipped;

            let score = (i === 0)
                ? -pvsMidgame(nextO, nextP, depth - 1, -beta, -alpha, 1)
                : -pvsMidgame(nextO, nextP, depth - 1, -alpha - 1, -alpha, 1);

            if (i > 0 && score > alpha && score < beta && !abortSearch) {
                score = -pvsMidgame(nextO, nextP, depth - 1, -beta, -alpha, 1);
            }
            if (abortSearch) break;

            if (score > bestScore) { bestScore = score; bestMove = sq; }
            if (score > alpha) alpha = score;
        }

        if (!abortSearch) storeTT(P, O, bestScore, depth, TT_EXACT, bestMove);
        return { move: bestMove, score: bestScore };
    }

    function generateOrderedMovesEndgame(P, O, emptyMask, ply, ttMove) {
        let movesMask = getMoves(P, O);
        if (movesMask === 0n) return 0;

        let count = 0;
        const movesArr = moveBuffer[ply];
        const scoresArr = scoreBuffer[ply];

        while (movesMask !== 0n) {
            const sq = trailingZeroCount(movesMask);
            movesMask &= movesMask - 1n;

            let priority;
            if (sq === ttMove) {
                priority = 1000000;
            } else {
                const flipped = getFlipped(P, O, sq);
                const oppMob = popCount(getMoves(O ^ flipped, P | BIT[sq] | flipped));
                const quadParity = popCount(emptyMask & QuadrantMasks[sq]) & 1;
                priority = quadParity * 90 - oppMob * 45 + SquarePriority[sq];
            }

            let j = count - 1;
            while (j >= 0 && scoresArr[j] < priority) {
                movesArr[j + 1] = movesArr[j];
                scoresArr[j + 1] = scoresArr[j];
                j--;
            }
            movesArr[j + 1] = sq;
            scoresArr[j + 1] = priority;
            count++;
        }
        return count;
    }

    function solveEndgameLow(P, O, empties, alpha, beta) {
        nodesVisited++;
        if (empties === 0) return popCount(P) - popCount(O);

        if (empties === 1) {
            const lastSq = trailingZeroCount(MASK64 ^ (P | O));
            const myDiscs = popCount(P);
            const flipped = getFlipped(P, O, lastSq);
            if (flipped !== 0n) return 2 * (myDiscs + 1 + popCount(flipped)) - 64;
            const oppFlipped = getFlipped(O, P, lastSq);
            if (oppFlipped !== 0n) return 2 * (myDiscs - popCount(oppFlipped)) - 64;
            const oppDiscs = 63 - myDiscs;
            return (myDiscs > oppDiscs) ? (myDiscs - oppDiscs + 1) : ((myDiscs < oppDiscs) ? (myDiscs - oppDiscs - 1) : 0);
        }

        let movesMask = getMoves(P, O);
        if (movesMask === 0n) {
            if (getMoves(O, P) === 0n) return evaluateTerminal(P, O);
            return -solveEndgameLow(O, P, empties, -beta, -alpha);
        }

        let bestScore = -64;
        while (movesMask !== 0n) {
            const sq = trailingZeroCount(movesMask);
            movesMask &= movesMask - 1n;
            const flipped = getFlipped(P, O, sq);
            const score = -solveEndgameLow(O ^ flipped, P | BIT[sq] | flipped, empties - 1, -beta, -alpha);
            if (score > bestScore) bestScore = score;
            if (score > alpha) {
                alpha = score;
                if (alpha >= beta) return bestScore;
            }
        }
        return bestScore;
    }

    function solveEndgame(P, O, empties, alpha, beta, ply) {
        if (empties <= 6) return solveEndgameLow(P, O, empties, alpha, beta);

        nodesVisited++;
        if ((nodesVisited & 1023) === 0 && (performance.now() - searchStartTime) >= timeLimitMs) {
            abortSearch = true;
            return 0;
        }

        const origAlpha = alpha;
        let ttMove = -1;
        const ttIdx = hashBoardIndex(P, O);
        if (ttFlag[ttIdx] !== TT_EMPTY && ttP[ttIdx] === P && ttO[ttIdx] === O && ttGeneration[ttIdx] === currentGeneration) {
            ttMove = ttBestMove[ttIdx];
            if (ttDepth[ttIdx] >= empties) {
                const flag = ttFlag[ttIdx];
                const score = ttScore[ttIdx];
                if (flag === TT_EXACT) return score;
                if (flag === TT_LOWER && score > alpha) alpha = score;
                else if (flag === TT_UPPER && score < beta) beta = score;
                if (alpha >= beta) return score;
            }
        }

        const count = generateOrderedMovesEndgame(P, O, MASK64 ^ (P | O), ply, ttMove);
        if (count === 0) {
            if (getMoves(O, P) === 0n) return evaluateTerminal(P, O);
            return -solveEndgame(O, P, empties, -beta, -alpha, ply + 1);
        }

        let bestScore = -64;
        let bestMove = moveBuffer[ply][0];

        for (let i = 0; i < count; i++) {
            const sq = moveBuffer[ply][i];
            const flipped = getFlipped(P, O, sq);
            const nextP = P | BIT[sq] | flipped;
            const nextO = O ^ flipped;

            let score = (i === 0)
                ? -solveEndgame(nextO, nextP, empties - 1, -beta, -alpha, ply + 1)
                : -solveEndgame(nextO, nextP, empties - 1, -alpha - 1, -alpha, ply + 1);

            if (i > 0 && score > alpha && score < beta && !abortSearch) {
                score = -solveEndgame(nextO, nextP, empties - 1, -beta, -alpha, ply + 1);
            }
            if (abortSearch) return 0;

            if (score > bestScore) { bestScore = score; bestMove = sq; }
            if (score > alpha) {
                alpha = score;
                if (alpha >= beta) break;
            }
        }

        const flag = (bestScore <= origAlpha) ? TT_UPPER : ((bestScore >= beta) ? TT_LOWER : TT_EXACT);
        storeTT(P, O, bestScore, empties, flag, bestMove);
        return bestScore;
    }

    function searchRootEndgame(P, O, empties, preferredMove, alpha, beta) {
        const count = generateOrderedMovesEndgame(P, O, MASK64 ^ (P | O), 0, preferredMove);
        let bestMove = moveBuffer[0][0];
        let bestScore = -64;

        for (let i = 0; i < count; i++) {
            const sq = moveBuffer[0][i];
            const flipped = getFlipped(P, O, sq);
            const nextP = P | BIT[sq] | flipped;
            const nextO = O ^ flipped;

            let score = (i === 0)
                ? -solveEndgame(nextO, nextP, empties - 1, -beta, -alpha, 1)
                : -solveEndgame(nextO, nextP, empties - 1, -alpha - 1, -alpha, 1);

            if (i > 0 && score > alpha && score < beta && !abortSearch) {
                score = -solveEndgame(nextO, nextP, empties - 1, -beta, -alpha, 1);
            }
            if (abortSearch) break;

            if (score > bestScore) { bestScore = score; bestMove = sq; }
            if (score > alpha) alpha = score;
            if (alpha >= beta) break;
        }
        return { move: bestMove, score: bestScore };
    }

    function reset() {
        if (!withSearchTables) return;
        historyTable[0].fill(0);
        historyTable[1].fill(0);
        currentGeneration = (currentGeneration + 1) & 0xFF;
        if (currentGeneration === 0) currentGeneration = 1;
    }

    function search(myBits, oppBits, emptyCount, fallbackLabel) {
        nodesVisited = 0;
        abortSearch = false;
        currentGeneration = (currentGeneration + 1) & 0xFF;
        if (currentGeneration === 0) currentGeneration = 1;
        searchStartTime = performance.now();

        const legalMask = getMoves(myBits, oppBits);
        if (legalMask === 0n) return { bestSq: -1, advantageText: fallbackLabel };

        if ((legalMask & (legalMask - 1n)) === 0n) {
            const onlySq = trailingZeroCount(legalMask);
            const flipped = getFlipped(myBits, oppBits, onlySq);
            const nextMy = myBits | BIT[onlySq] | flipped;
            const nextOpp = oppBits ^ flipped;
            if (emptyCount === 1) {
                return { bestSq: onlySq, advantageText: getAdvantageLabel(popCount(nextMy) - popCount(nextOpp), true) };
            }
            return { bestSq: onlySq, advantageText: getAdvantageLabel(evaluateMidgame(nextMy, nextOpp), false) };
        }

        timeLimitMs = (emptyCount <= ENDGAME_SOLVE_THRESHOLD) ? 260 : 950;
        let bestMove = trailingZeroCount(legalMask);
        let bestScore = 0;

        const maxDepth = Math.min(emptyCount, (emptyCount <= ENDGAME_SOLVE_THRESHOLD) ? 8 : 12);
        for (let depth = 2; depth <= maxDepth; depth++) {
            const res = searchRootMidgame(myBits, oppBits, depth, bestMove);
            if (abortSearch && depth > 3) break;
            bestMove = res.move;
            bestScore = res.score;
            if (performance.now() - searchStartTime > timeLimitMs * 0.5) break;
        }

        if (emptyCount <= ENDGAME_SOLVE_THRESHOLD) {
            currentGeneration = (currentGeneration + 2) & 0xFF;
            if (currentGeneration === 0) currentGeneration = 1;
            abortSearch = false;
            timeLimitMs = (emptyCount >= 12) ? 1800 : 1200;

            const wldRes = searchRootEndgame(myBits, oppBits, emptyCount, bestMove, -1, 1);
            if (!abortSearch) {
                bestMove = wldRes.move;
                const wldScore = wldRes.score;
                if (emptyCount <= 12 || (performance.now() - searchStartTime) < 900) {
                    const low  = (wldScore > 0) ? 1 : ((wldScore < 0) ? -64 : -1);
                    const high = (wldScore > 0) ? 64 : ((wldScore < 0) ? -1 : 1);
                    const exactRes = searchRootEndgame(myBits, oppBits, emptyCount, bestMove, low, high);
                    if (!abortSearch) {
                        return { bestSq: exactRes.move, advantageText: getAdvantageLabel(exactRes.score, true) };
                    }
                }
                return { bestSq: bestMove, advantageText: getAdvantageLabel(wldScore, true) };
            }
        }

        return { bestSq: bestMove, advantageText: getAdvantageLabel(bestScore, false) };
    }

    return {
        BIT,
        popCount,
        trailingZeroCount,
        getMoves,
        getFlipped,
        evaluateMidgame,
        getAdvantageLabel,
        reset,
        search
    };
}

// 主執行緒只建立輕量規則工具（不分配大型置換表）
const BoardCore = createOthelloEngine(false);

// ==================== 2. 背景 Web Worker AI 控制器 ====================
const AIWorkerManager = (() => {
    let worker = null;
    let fallbackEngine = null;
    let requestId = 0;
    let pendingCallback = null;

    function initWorker() {
        try {
            const workerCode = `
                "use strict";
                ${createOthelloEngine.toString()}
                const engine = createOthelloEngine(true);
                self.onmessage = function(e) {
                    const msg = e.data;
                    if (msg.type === "reset") {
                        engine.reset();
                    } else if (msg.type === "search") {
                        const res = engine.search(
                            BigInt(msg.myBits),
                            BigInt(msg.oppBits),
                            msg.emptyCount,
                            msg.fallbackLabel
                        );
                        self.postMessage({
                            id: msg.id,
                            bestSq: res.bestSq,
                            advantageText: res.advantageText
                        });
                    }
                };
            `;
            const blob = new Blob([workerCode], { type: "application/javascript" });
            const url = URL.createObjectURL(blob);
            worker = new Worker(url);
            URL.revokeObjectURL(url);

            worker.onmessage = (e) => {
                const data = e.data;
                if (data.id === requestId && pendingCallback) {
                    const cb = pendingCallback;
                    pendingCallback = null;
                    cb(data);
                }
            };
            worker.onerror = () => {
                // 若環境不允許 Worker，自動降級回主執行緒備援
                worker = null;
                if (!fallbackEngine) fallbackEngine = createOthelloEngine(true);
            };
        } catch {
            worker = null;
            fallbackEngine = createOthelloEngine(true);
        }
    }

    initWorker();

    function cancelAndReset() {
        requestId++;
        pendingCallback = null;
        if (worker) {
            worker.postMessage({ type: "reset" });
        } else if (fallbackEngine) {
            fallbackEngine.reset();
        }
    }

    function requestMove(myBits, oppBits, emptyCount, fallbackLabel, minDelayMs, onResult) {
        const myId = ++requestId;
        const startAt = performance.now();

        const deliver = (res) => {
            if (myId !== requestId) return;
            const elapsed = performance.now() - startAt;
            const remain = Math.max(0, minDelayMs - elapsed);
            if (remain > 0) {
                setTimeout(() => {
                    if (myId === requestId) onResult(res);
                }, remain);
            } else {
                onResult(res);
            }
        };

        if (worker) {
            pendingCallback = deliver;
            worker.postMessage({
                type: "search",
                id: myId,
                myBits: myBits.toString(),
                oppBits: oppBits.toString(),
                emptyCount,
                fallbackLabel
            });
        } else {
            if (!fallbackEngine) fallbackEngine = createOthelloEngine(true);
            setTimeout(() => {
                if (myId !== requestId) return;
                const res = fallbackEngine.search(myBits, oppBits, emptyCount, fallbackLabel);
                deliver(res);
            }, 60);
        }
    }

    return { cancelAndReset, requestMove };
})();

// ==================== 3. EDM 下棋音效合成器（高音量＋動態壓縮） ====================
const SoundFX = (() => {
    let ctx = null;
    let masterBus = null;
    let enabled = true;

    function getBus() {
        if (!ctx) {
            const AudioCtx = window.AudioContext || window.webkitAudioContext;
            if (!AudioCtx) return null;
            ctx = new AudioCtx();
            const comp = ctx.createDynamicsCompressor();
            comp.threshold.setValueAtTime(-10, ctx.currentTime);
            comp.knee.setValueAtTime(16, ctx.currentTime);
            comp.ratio.setValueAtTime(6, ctx.currentTime);
            comp.attack.setValueAtTime(0.003, ctx.currentTime);
            comp.release.setValueAtTime(0.14, ctx.currentTime);

            masterBus = ctx.createGain();
            masterBus.gain.setValueAtTime(2.1, ctx.currentTime);
            masterBus.connect(comp).connect(ctx.destination);
        }
        if (ctx.state === "suspended") ctx.resume().catch(() => {});
        return { ctx, out: masterBus };
    }

    function playPlace(isHuman) {
        if (!enabled) return;
        const bus = getBus();
        if (!bus) return;
        const { ctx: c, out } = bus;
        const now = c.currentTime;

        const bass = c.createOscillator();
        const bassGain = c.createGain();
        bass.type = "sine";
        bass.frequency.setValueAtTime(isHuman ? 195 : 235, now);
        bass.frequency.exponentialRampToValueAtTime(45, now + 0.16);
        bassGain.gain.setValueAtTime(0.9, now);
        bassGain.gain.exponentialRampToValueAtTime(0.001, now + 0.18);
        bass.connect(bassGain).connect(out);
        bass.start(now);
        bass.stop(now + 0.19);

        const click = c.createOscillator();
        const clickGain = c.createGain();
        click.type = "square";
        click.frequency.setValueAtTime(isHuman ? 1280 : 1560, now);
        click.frequency.exponentialRampToValueAtTime(320, now + 0.035);
        clickGain.gain.setValueAtTime(0.36, now);
        clickGain.gain.exponentialRampToValueAtTime(0.001, now + 0.042);
        click.connect(clickGain).connect(out);
        click.start(now);
        click.stop(now + 0.046);

        const pluck = c.createOscillator();
        const filter = c.createBiquadFilter();
        const pluckGain = c.createGain();
        pluck.type = isHuman ? "sawtooth" : "triangle";
        pluck.frequency.setValueAtTime(isHuman ? 523.25 : 659.25, now);
        pluck.frequency.exponentialRampToValueAtTime(isHuman ? 261.63 : 440, now + 0.14);
        filter.type = "lowpass";
        filter.frequency.setValueAtTime(4400, now);
        filter.frequency.exponentialRampToValueAtTime(550, now + 0.15);
        pluckGain.gain.setValueAtTime(0.55, now);
        pluckGain.gain.exponentialRampToValueAtTime(0.001, now + 0.16);
        pluck.connect(filter).connect(pluckGain).connect(out);
        pluck.start(now);
        pluck.stop(now + 0.17);
    }

    function playFlip(stepIndex, isHuman) {
        if (!enabled) return;
        const bus = getBus();
        if (!bus) return;
        const { ctx: c, out } = bus;
        const scale = isHuman
            ? [523.25, 587.33, 659.25, 783.99, 880.0, 1046.5]
            : [440.0, 493.88, 554.37, 659.25, 739.99, 880.0];
        const freq = scale[Math.min(stepIndex, scale.length - 1)];
        const start = c.currentTime + stepIndex * 0.045;

        const osc = c.createOscillator();
        const gain = c.createGain();
        osc.type = "triangle";
        osc.frequency.setValueAtTime(freq, start);
        osc.frequency.exponentialRampToValueAtTime(freq * 1.18, start + 0.1);
        gain.gain.setValueAtTime(0.001, start);
        gain.gain.linearRampToValueAtTime(0.36, start + 0.015);
        gain.gain.exponentialRampToValueAtTime(0.001, start + 0.12);
        osc.connect(gain).connect(out);
        osc.start(start);
        osc.stop(start + 0.13);
    }

    function playButton() {
        if (!enabled) return;
        const bus = getBus();
        if (!bus) return;
        const { ctx: c, out } = bus;
        const now = c.currentTime;
        const osc = c.createOscillator();
        const gain = c.createGain();
        osc.type = "triangle";
        osc.frequency.setValueAtTime(720, now);
        osc.frequency.exponentialRampToValueAtTime(1080, now + 0.06);
        gain.gain.setValueAtTime(0.28, now);
        gain.gain.exponentialRampToValueAtTime(0.001, now + 0.075);
        osc.connect(gain).connect(out);
        osc.start(now);
        osc.stop(now + 0.08);
    }

    function playHover() {
        if (!enabled) return;
        const bus = getBus();
        if (!bus) return;
        const { ctx: c, out } = bus;
        const now = c.currentTime;
        const osc = c.createOscillator();
        const gain = c.createGain();
        osc.type = "sine";
        osc.frequency.setValueAtTime(980, now);
        gain.gain.setValueAtTime(0.09, now);
        gain.gain.exponentialRampToValueAtTime(0.001, now + 0.032);
        osc.connect(gain).connect(out);
        osc.start(now);
        osc.stop(now + 0.036);
    }

    function playGameOver(outcome) {
        if (!enabled) return;
        const bus = getBus();
        if (!bus) return;
        const { ctx: c, out } = bus;
        const notes = outcome === "win"
            ? [523.25, 659.25, 783.99, 1046.5]
            : outcome === "lose"
                ? [392.0, 349.23, 311.13, 261.63]
                : [440.0, 523.25, 587.33, 523.25];
        notes.forEach((freq, idx) => {
            const start = c.currentTime + idx * 0.11;
            const osc = c.createOscillator();
            const gain = c.createGain();
            osc.type = "sawtooth";
            osc.frequency.setValueAtTime(freq, start);
            gain.gain.setValueAtTime(0.3, start);
            gain.gain.exponentialRampToValueAtTime(0.001, start + 0.36);
            osc.connect(gain).connect(out);
            osc.start(start);
            osc.stop(start + 0.38);
        });
    }

    return {
        playPlace,
        playFlip,
        playButton,
        playHover,
        playGameOver,
        toggle() {
            enabled = !enabled;
            return enabled;
        }
    };
})();

// ==================== 4. 雙曲目背景音樂管理器（無縫防停循環） ====================
const MusicManager = (() => {
    const tracks = {
        lobby: { el: null, volume: 0.24, ready: false },
        game:  { el: null, volume: 0.15, ready: false }
    };

    let enabled = true;
    let scene = "lobby";
    let unlocked = false;

    function init(lobbyEl, gameEl) {
        tracks.lobby.el = lobbyEl;
        tracks.game.el = gameEl;

        Object.entries(tracks).forEach(([key, track]) => {
            const a = track.el;
            if (!a) return;

            a.loop = false;
            a.volume = track.volume;

            const markReady = () => { track.ready = true; };
            a.addEventListener("loadedmetadata", markReady);
            a.addEventListener("canplay", markReady);
            a.addEventListener("error", () => { track.ready = false; });

            a.addEventListener("timeupdate", () => {
                if (!enabled || scene !== key) return;
                if (Number.isFinite(a.duration) && a.duration > 1 && a.currentTime >= a.duration - 0.15) {
                    try { a.currentTime = 0; } catch {}
                    if (a.paused) a.play().catch(() => {});
                }
            });

            a.addEventListener("ended", () => {
                if (!enabled || scene !== key) return;
                restart(track);
            });
        });

        const unlock = () => {
            unlocked = true;
            syncPlayback();
        };
        window.addEventListener("pointerdown", unlock, { once: true });
        window.addEventListener("keydown", unlock, { once: true });

        syncPlayback();

        setInterval(() => {
            if (!enabled || !unlocked) return;
            const active = tracks[scene];
            if (!active || !active.el || !active.ready) return;
            const a = active.el;
            if (a.ended || (a.paused && !a.seeking)) {
                restart(active);
            }
        }, 1000);
    }

    function restart(track) {
        const a = track.el;
        if (!a) return;
        try { a.currentTime = 0; } catch {}
        a.volume = track.volume;
        const p = a.play();
        if (p && typeof p.catch === "function") {
            p.catch(() => {
                a.load();
                a.volume = track.volume;
                a.play().catch(() => {});
            });
        }
    }

    function syncPlayback() {
        Object.entries(tracks).forEach(([key, track]) => {
            const a = track.el;
            if (!a) return;
            if (key === scene && enabled) {
                a.volume = track.volume;
                if (a.ended) {
                    try { a.currentTime = 0; } catch {}
                }
                if (a.paused) {
                    a.play().then(() => { track.ready = true; }).catch(() => {});
                }
            } else if (!a.paused) {
                a.pause();
            }
        });
    }

    function setScene(nextScene) {
        const target = (nextScene === "lobby") ? "lobby" : "game";
        unlocked = true;
        if (scene !== target) {
            const prev = tracks[scene];
            if (prev && prev.el) {
                prev.el.pause();
                try { prev.el.currentTime = 0; } catch {}
            }
            scene = target;
        }
        syncPlayback();
    }

    function toggle() {
        unlocked = true;
        enabled = !enabled;
        syncPlayback();
        return enabled;
    }

    return { init, setScene, toggle };
})();

// ==================== 5. 主程式啟動 ====================
document.addEventListener("DOMContentLoaded", () => {
    const { BIT, popCount, trailingZeroCount, getMoves, getFlipped, evaluateMidgame, getAdvantageLabel } = BoardCore;

    const el = {
        lobbyBgmAudio:    document.getElementById("lobby-bgm-audio"),
        gameBgmAudio:     document.getElementById("game-bgm-audio"),
        btnBgmToggle:     document.getElementById("btn-bgm-toggle"),
        btnSfxToggle:     document.getElementById("btn-sfx-toggle"),

        moveHand:         document.getElementById("move-hand"),
        handHeldDisc:     document.getElementById("hand-held-disc"),

        screenLobby:      document.getElementById("screen-lobby"),
        screenGame:       document.getElementById("screen-game"),
        screenResult:     document.getElementById("screen-result"),

        btnStart:         document.getElementById("btn-start"),
        btnIntro:         document.getElementById("btn-intro"),
        modalIntro:       document.getElementById("modal-intro"),
        btnCloseIntro:    document.getElementById("btn-close-intro"),
        btnIntroOk:       document.getElementById("btn-intro-ok"),

        board:            document.getElementById("board"),
        coordsTop:        document.getElementById("coords-top"),
        coordsBottom:     document.getElementById("coords-bottom"),
        coordsLeft:       document.getElementById("coords-left"),
        coordsRight:      document.getElementById("coords-right"),

        ratioBlackFill:   document.getElementById("ratio-black-fill"),
        ratioWhiteFill:   document.getElementById("ratio-white-fill"),
        ratioSpark:       document.getElementById("ratio-spark"),
        ratioBlackPct:    document.getElementById("ratio-black-pct"),
        ratioWhitePct:    document.getElementById("ratio-white-pct"),

        cardBlack:        document.getElementById("card-black"),
        cardWhite:        document.getElementById("card-white"),
        scoreBlack:       document.getElementById("score-black"),
        scoreWhite:       document.getElementById("score-white"),
        aiThinkingBadge:  document.getElementById("ai-thinking-badge"),
        statusMessage:    document.getElementById("status-message"),
        advantageText:    document.getElementById("advantage-text"),

        btnUndo:          document.getElementById("btn-undo"),
        btnRestart:       document.getElementById("btn-restart"),
        btnBackLobby:     document.getElementById("btn-back-lobby"),
        toastBanner:      document.getElementById("toast-banner"),

        resultTitle:      document.getElementById("result-title"),
        resultSubtitle:   document.getElementById("result-subtitle"),
        resultBlackCnt:   document.getElementById("result-black-count"),
        resultWhiteCnt:   document.getElementById("result-white-count"),
        resultBarBlack:   document.getElementById("result-bar-black"),
        resultBarWhite:   document.getElementById("result-bar-white"),
        btnResultLobby:   document.getElementById("btn-result-lobby"),
        btnResultRematch: document.getElementById("btn-result-rematch")
    };

    const state = {
        blackBits: 0n,
        whiteBits: 0n,
        currentTurn: BLACK,
        isGameOver: false,
        isAiThinking: false,
        isAnimatingMove: false,
        lastMoveSq: -1,
        advantageText: "目前雙方均勢",
        historyStack: [],
        handTimers: [],
        handRafIds: [],
        toastTimerId: null,
        hoverSq: -1,
        hoverFlipSqs: []
    };

    const cellElements = new Array(64);

    // ----- 工具函式 -----
    function showScreen(target) {
        [el.screenLobby, el.screenGame, el.screenResult].forEach(s => {
            if (s) s.classList.remove("active");
        });
        if (target) target.classList.add("active");
    }

    function showToast(msg, duration = 1500) {
        if (!el.toastBanner) return;
        el.toastBanner.textContent = msg;
        el.toastBanner.classList.add("show");
        clearTimeout(state.toastTimerId);
        state.toastTimerId = setTimeout(() => {
            el.toastBanner.classList.remove("show");
        }, duration);
    }

    function formatCoord(sq) {
        if (sq < 0 || sq >= 64) return "PASS";
        return `${String.fromCharCode(65 + (sq & 7))}${(sq >> 3) + 1}`;
    }

    // ----- 無強制重排的手部放棋動畫（雙 RAF 平滑進場） -----
    function cancelHandAnimation() {
        state.handTimers.forEach(id => clearTimeout(id));
        state.handTimers = [];
        state.handRafIds.forEach(id => cancelAnimationFrame(id));
        state.handRafIds = [];
        state.isAnimatingMove = false;
        if (el.moveHand) {
            el.moveHand.style.transition = "none";
            el.moveHand.classList.remove("visible", "player-hand", "ai-hand");
        }
        if (el.handHeldDisc) {
            el.handHeldDisc.classList.remove("released");
        }
    }

    function playHandPlaceAnimation(sq, color, cachedRect, onDiscDrop, onDone) {
        cancelHandAnimation();
        if (!el.moveHand || !el.handHeldDisc || !cellElements[sq]) {
            if (onDiscDrop) onDiscDrop();
            if (onDone) onDone();
            return;
        }

        state.isAnimatingMove = true;
        const rect = cachedRect || cellElements[sq].getBoundingClientRect();
        const tx = rect.left + rect.width / 2;
        const ty = rect.top + rect.height / 2;
        const discSize = Math.max(28, rect.width * 0.82);

        const isPlayer = (color === BLACK);
        const hand = el.moveHand;
        const heldDisc = el.handHeldDisc;

        hand.className = `move-hand ${isPlayer ? "player-hand" : "ai-hand"}`;
        heldDisc.className = `hand-held-disc ${isPlayer ? "disc-black-design" : "disc-white-design"}`;
        heldDisc.style.width = `${discSize}px`;
        heldDisc.style.height = `${discSize}px`;

        const startX   = isPlayer ? tx - 140 : tx + 140;
        const startY   = isPlayer ? window.innerHeight + 130 : -150;
        const startRot = isPlayer ? -18 : 162;
        const dropRot  = isPlayer ? -5 : 175;
        const endX     = isPlayer ? tx - 110 : tx + 110;
        const endY     = isPlayer ? window.innerHeight + 150 : -170;

        // 1. 放到起點（無 transition，絕不呼叫 offsetWidth 強迫同步重排）
        hand.style.transition = "none";
        hand.style.transform = `translate3d(${startX}px, ${startY}px, 0) rotate(${startRot}deg) scale(1.12)`;

        // 2. 用雙層 requestAnimationFrame 等瀏覽器自然完成該幀後順滑滑入
        const raf1 = requestAnimationFrame(() => {
            const raf2 = requestAnimationFrame(() => {
                hand.classList.add("visible");
                hand.style.transition = "transform 0.24s cubic-bezier(0.22, 1, 0.36, 1), opacity 0.12s ease";
                hand.style.transform = `translate3d(${tx}px, ${ty}px, 0) rotate(${dropRot}deg) scale(1)`;

                const tDrop = setTimeout(() => {
                    hand.style.transition = "transform 0.08s ease-out";
                    hand.style.transform = `translate3d(${tx}px, ${ty}px, 0) rotate(${dropRot}deg) scale(0.91)`;
                    heldDisc.classList.add("released");
                    if (onDiscDrop) onDiscDrop();
                }, 235);

                const tRetract = setTimeout(() => {
                    hand.style.transition = "transform 0.24s cubic-bezier(0.55, 0, 0.85, 0.45), opacity 0.2s ease";
                    hand.style.transform = `translate3d(${endX}px, ${endY}px, 0) rotate(${startRot}deg) scale(1.06)`;
                    hand.classList.remove("visible");
                }, 330);

                const tFinish = setTimeout(() => {
                    state.isAnimatingMove = false;
                    state.handTimers = [];
                    if (onDone) onDone();
                }, 550);

                state.handTimers.push(tDrop, tRetract, tFinish);
            });
            state.handRafIds.push(raf2);
        });
        state.handRafIds.push(raf1);
    }

    // ----- 棋盤建構與渲染 -----
    function buildBoardDOM() {
        const cols = ["A", "B", "C", "D", "E", "F", "G", "H"];
        const rows = ["1", "2", "3", "4", "5", "6", "7", "8"];
        el.coordsTop.innerHTML = cols.map(c => `<span>${c}</span>`).join("");
        el.coordsBottom.innerHTML = cols.map(c => `<span>${c}</span>`).join("");
        el.coordsLeft.innerHTML = rows.map(r => `<span>${r}</span>`).join("");
        el.coordsRight.innerHTML = rows.map(r => `<span>${r}</span>`).join("");

        el.board.innerHTML = "";
        for (let sq = 0; sq < 64; sq++) {
            const cell = document.createElement("div");
            cell.className = "cell";
            cell.dataset.sq = String(sq);
            cell.addEventListener("mouseenter", () => handleCellHover(sq));
            cell.addEventListener("mouseleave", clearHoverPreview);
            cell.addEventListener("click", () => handleCellClick(sq));
            el.board.appendChild(cell);
            cellElements[sq] = cell;
        }
    }

    function createDiscElement(color, isNew) {
        const disc = document.createElement("div");
        disc.className = `disc-3d ${color === BLACK ? "is-black" : "is-white"}${isNew ? " just-placed" : ""}`;
        disc.innerHTML = `
            <div class="disc-face face-black disc-black-design">
                <span class="core-ring"></span>
                <span class="core-emblem"></span>
            </div>
            <div class="disc-face face-white disc-white-design">
                <span class="core-ring"></span>
                <span class="core-emblem"></span>
            </div>
        `;
        return disc;
    }

    function renderBoardFull() {
        for (let sq = 0; sq < 64; sq++) {
            const cell = cellElements[sq];
            cell.innerHTML = "";
            cell.classList.remove("legal", "last-move", "will-flip");
            if ((state.blackBits & BIT[sq]) !== 0n) cell.appendChild(createDiscElement(BLACK, false));
            else if ((state.whiteBits & BIT[sq]) !== 0n) cell.appendChild(createDiscElement(WHITE, false));
        }
        if (state.lastMoveSq >= 0) cellElements[state.lastMoveSq].classList.add("last-move");
        refreshLegalHints();
    }

    function animateMoveOnBoard(placedSq, flippedMask, color) {
        for (let sq = 0; sq < 64; sq++) {
            const cell = cellElements[sq];
            cell.classList.remove("last-move", "legal", "will-flip");
            const hint = cell.querySelector(".legal-hint");
            if (hint) hint.remove();
        }

        const placedCell = cellElements[placedSq];
        placedCell.innerHTML = "";
        placedCell.appendChild(createDiscElement(color, true));
        placedCell.classList.add("last-move");

        SoundFX.playPlace(color === BLACK);

        const pr = placedSq >> 3;
        const pc = placedSq & 7;
        const flippedList = [];
        let mask = flippedMask;
        while (mask !== 0n) {
            const sq = trailingZeroCount(mask);
            mask &= mask - 1n;
            flippedList.push({ sq, dist: Math.max(Math.abs((sq >> 3) - pr), Math.abs((sq & 7) - pc)) });
        }
        flippedList.sort((a, b) => a.dist - b.dist);

        flippedList.forEach((item, idx) => {
            const disc = cellElements[item.sq].querySelector(".disc-3d");
            if (disc) {
                disc.style.transitionDelay = `${item.dist * 55}ms`;
                disc.classList.remove("is-black", "is-white", "just-placed");
                disc.classList.add(color === BLACK ? "is-black" : "is-white");
                setTimeout(() => { disc.style.transitionDelay = "0ms"; }, item.dist * 55 + 600);
            }
            SoundFX.playFlip(idx, color === BLACK);
        });
    }

    function refreshLegalHints() {
        for (let sq = 0; sq < 64; sq++) {
            const cell = cellElements[sq];
            if (cell.classList.contains("legal")) {
                cell.classList.remove("legal");
                const hint = cell.querySelector(".legal-hint");
                if (hint) hint.remove();
            }
        }
        if (state.isGameOver || state.isAiThinking || state.isAnimatingMove || state.currentTurn !== BLACK) return;

        let legalMask = getMoves(state.blackBits, state.whiteBits);
        while (legalMask !== 0n) {
            const sq = trailingZeroCount(legalMask);
            legalMask &= legalMask - 1n;
            const cell = cellElements[sq];
            cell.classList.add("legal");
            const hint = document.createElement("div");
            hint.className = "legal-hint";
            cell.appendChild(hint);
        }
    }

    // 精準清除懸停預覽（只操作上次亮起的格子，不再每次掃描 64 格）
    function clearHoverPreview() {
        if (state.hoverSq >= 0) {
            const cell = cellElements[state.hoverSq];
            const ghost = cell.querySelector(".hover-ghost");
            if (ghost) ghost.remove();
            const badge = cell.querySelector(".flip-count-badge");
            if (badge) badge.remove();
            state.hoverSq = -1;
        }
        if (state.hoverFlipSqs.length > 0) {
            for (let i = 0; i < state.hoverFlipSqs.length; i++) {
                cellElements[state.hoverFlipSqs[i]].classList.remove("will-flip");
            }
            state.hoverFlipSqs = [];
        }
    }

    function handleCellHover(sq) {
        clearHoverPreview();
        if (state.isGameOver || state.isAiThinking || state.isAnimatingMove || state.currentTurn !== BLACK) return;

        const flipped = getFlipped(state.blackBits, state.whiteBits, sq);
        if (flipped === 0n) return;

        SoundFX.playHover();
        state.hoverSq = sq;
        const cell = cellElements[sq];

        const ghost = document.createElement("div");
        ghost.className = "hover-ghost disc-black-design";
        ghost.innerHTML = `<span class="core-ring"></span><span class="core-emblem"></span>`;
        cell.appendChild(ghost);

        const badge = document.createElement("div");
        badge.className = "flip-count-badge";
        badge.textContent = `+${popCount(flipped)}`;
        cell.appendChild(badge);

        let mask = flipped;
        while (mask !== 0n) {
            const fSq = trailingZeroCount(mask);
            mask &= mask - 1n;
            cellElements[fSq].classList.add("will-flip");
            state.hoverFlipSqs.push(fSq);
        }
    }

    // ----- 遊戲流程 -----
    function applyMoveBits(sq, flipped, color) {
        if (color === BLACK) {
            state.blackBits |= (BIT[sq] | flipped);
            state.whiteBits ^= flipped;
        } else {
            state.whiteBits |= (BIT[sq] | flipped);
            state.blackBits ^= flipped;
        }
    }

    function initGame() {
        AIWorkerManager.cancelAndReset();
        cancelHandAnimation();

        state.whiteBits = BIT[27] | BIT[36];
        state.blackBits = BIT[28] | BIT[35];
        state.currentTurn = BLACK;
        state.isGameOver = false;
        state.isAiThinking = false;
        state.lastMoveSq = -1;
        state.advantageText = "目前雙方均勢";
        state.historyStack = [];

        clearHoverPreview();
        renderBoardFull();
        el.statusMessage.textContent = "輪到玩家落子（請點擊亮點）";
        updateUI();
    }

    function handleCellClick(sq) {
        if (state.isGameOver || state.isAiThinking || state.isAnimatingMove || state.currentTurn !== BLACK) return;
        const flipped = getFlipped(state.blackBits, state.whiteBits, sq);
        if (flipped === 0n) return;

        // 讀寫分離：先讀取目標格座標，再做所有 DOM 修改，避免觸發同步重排
        const targetRect = cellElements[sq].getBoundingClientRect();

        clearHoverPreview();
        state.historyStack.push({
            blackBits: state.blackBits,
            whiteBits: state.whiteBits,
            currentTurn: state.currentTurn,
            lastMoveSq: state.lastMoveSq,
            advantageText: state.advantageText
        });

        for (let i = 0; i < 64; i++) {
            const cell = cellElements[i];
            if (cell.classList.contains("legal")) {
                cell.classList.remove("legal");
                const hint = cell.querySelector(".legal-hint");
                if (hint) hint.remove();
            }
        }

        playHandPlaceAnimation(
            sq,
            BLACK,
            targetRect,
            () => {
                applyMoveBits(sq, flipped, BLACK);
                state.lastMoveSq = sq;
                state.advantageText = getAdvantageLabel(evaluateMidgame(state.whiteBits, state.blackBits), false);
                animateMoveOnBoard(sq, flipped, BLACK);
                el.statusMessage.textContent = `玩家落於 ${formatCoord(sq)}`;
                updateUI();
            },
            () => {
                updateUI();
                advanceTurn();
            }
        );
        updateUI();
    }

    function advanceTurn() {
        const bMoves = getMoves(state.blackBits, state.whiteBits);
        const wMoves = getMoves(state.whiteBits, state.blackBits);

        if (bMoves === 0n && wMoves === 0n) {
            finishGame();
            return;
        }

        const nextPlayer = 3 - state.currentTurn;
        const nextMoves = (nextPlayer === BLACK) ? bMoves : wMoves;

        if (nextMoves !== 0n) {
            state.currentTurn = nextPlayer;
            updateUI();
            if (state.currentTurn === WHITE) scheduleAiTurn(320);
            else refreshLegalHints();
        } else if (nextPlayer === BLACK) {
            showToast("玩家無子可下，PASS！由電腦繼續落子");
            el.statusMessage.textContent = "玩家 PASS，由電腦連續落子...";
            updateUI();
            scheduleAiTurn(820);
        } else {
            showToast("電腦無子可下，PASS！由玩家繼續落子");
            el.statusMessage.textContent = "電腦 PASS，輪到玩家繼續落子！";
            updateUI();
            refreshLegalHints();
        }
    }

    function scheduleAiTurn(minDelayMs = 320) {
        state.isAiThinking = true;
        updateUI();

        const myBits = state.whiteBits;
        const oppBits = state.blackBits;
        const emptyCount = 64 - popCount(myBits | oppBits);

        // 交由背景 Web Worker 運算，完全不阻塞畫面與背景動畫
        AIWorkerManager.requestMove(myBits, oppBits, emptyCount, state.advantageText, minDelayMs, (result) => {
            if (state.isGameOver) return;

            if (result.bestSq >= 0) {
                const flipped = getFlipped(myBits, oppBits, result.bestSq);
                const targetRect = cellElements[result.bestSq].getBoundingClientRect();

                playHandPlaceAnimation(
                    result.bestSq,
                    WHITE,
                    targetRect,
                    () => {
                        applyMoveBits(result.bestSq, flipped, WHITE);
                        state.lastMoveSq = result.bestSq;
                        state.advantageText = result.advantageText;
                        animateMoveOnBoard(result.bestSq, flipped, WHITE);
                        el.statusMessage.textContent = `電腦落於 ${formatCoord(result.bestSq)}，輪到玩家！`;
                        updateUI();
                    },
                    () => {
                        state.isAiThinking = false;
                        updateUI();
                        advanceTurn();
                    }
                );
            } else {
                state.isAiThinking = false;
                updateUI();
                advanceTurn();
            }
        });
    }

    function handleUndo() {
        if (state.isAiThinking || state.isAnimatingMove || state.historyStack.length === 0) return;
        SoundFX.playButton();

        const prev = state.historyStack.pop();
        state.blackBits = prev.blackBits;
        state.whiteBits = prev.whiteBits;
        state.currentTurn = prev.currentTurn;
        state.lastMoveSq = prev.lastMoveSq;
        state.advantageText = prev.advantageText;
        state.isGameOver = false;

        clearHoverPreview();
        renderBoardFull();
        el.statusMessage.textContent = "已悔棋！請重新選擇落子位置";
        updateUI();
    }

    function updateUI() {
        const bCount = popCount(state.blackBits);
        const wCount = popCount(state.whiteBits);
        const total = bCount + wCount;
        const bPct = total > 0 ? Math.round((bCount / total) * 100) : 50;
        const wPct = 100 - bPct;

        el.scoreBlack.textContent = String(bCount);
        el.scoreWhite.textContent = String(wCount);
        el.ratioBlackFill.style.width = `${bPct}%`;
        el.ratioWhiteFill.style.width = `${wPct}%`;
        el.ratioSpark.style.left = `${bPct}%`;
        el.ratioBlackPct.textContent = `${bPct}%`;
        el.ratioWhitePct.textContent = `${wPct}%`;

        el.cardBlack.classList.toggle("active-turn", !state.isGameOver && state.currentTurn === BLACK);
        el.cardWhite.classList.toggle("active-turn", !state.isGameOver && state.currentTurn === WHITE);
        el.aiThinkingBadge.classList.toggle("visible", state.isAiThinking);
        el.advantageText.textContent = `局勢評估：${state.advantageText}`;

        const locked = state.isAiThinking || state.isAnimatingMove;
        el.btnUndo.disabled = locked || state.historyStack.length === 0;
        el.btnRestart.disabled = locked;
    }

    function finishGame() {
        state.isGameOver = true;
        state.isAiThinking = false;
        clearHoverPreview();
        updateUI();

        const bCount = popCount(state.blackBits);
        const wCount = popCount(state.whiteBits);
        const bPct = (bCount / Math.max(1, bCount + wCount)) * 100;

        let outcome = "draw";
        if (bCount > wCount) {
            outcome = "win";
            el.resultTitle.textContent = "PLAYER WINS!";
            el.resultSubtitle.textContent = "太神啦！你成功擊敗了AI！";
        } else if (wCount > bCount) {
            outcome = "lose";
            el.resultTitle.textContent = "AI DOMINATES!";
            el.resultSubtitle.textContent = "蝴蝶飛不過蒼海，誰能忍心責怪！";
        } else {
            el.resultTitle.textContent = "PERFECT DRAW!";
            el.resultSubtitle.textContent = "勢均力敵！雙方戰成平手！";
        }

        el.resultBlackCnt.textContent = String(bCount);
        el.resultWhiteCnt.textContent = String(wCount);
        el.resultBarBlack.style.width = `${bPct}%`;
        el.resultBarWhite.style.width = `${100 - bPct}%`;
        el.statusMessage.textContent = "對局結束，正在進入結算舞台...";

        setTimeout(() => {
            SoundFX.playGameOver(outcome);
            showScreen(el.screenResult);
        }, 950);
    }

    // ----- 綁定按鈕事件 -----
    el.btnStart.addEventListener("click", () => {
        SoundFX.playButton();
        initGame();
        showScreen(el.screenGame);
        MusicManager.setScene("game");
    });

    const closeIntro = () => {
        SoundFX.playButton();
        el.modalIntro.classList.remove("open");
        el.modalIntro.setAttribute("aria-hidden", "true");
    };

    el.btnIntro.addEventListener("click", () => {
        SoundFX.playButton();
        el.modalIntro.classList.add("open");
        el.modalIntro.setAttribute("aria-hidden", "false");
    });
    el.btnCloseIntro.addEventListener("click", closeIntro);
    el.btnIntroOk.addEventListener("click", closeIntro);
    el.modalIntro.addEventListener("click", (e) => {
        if (e.target === el.modalIntro) closeIntro();
    });

    el.btnUndo.addEventListener("click", handleUndo);

    el.btnRestart.addEventListener("click", () => {
        if (state.isAiThinking || state.isAnimatingMove) return;
        SoundFX.playButton();
        initGame();
        showToast("已重新開局！玩家執黑先手", 1200);
    });

    el.btnBackLobby.addEventListener("click", () => {
        SoundFX.playButton();
        AIWorkerManager.cancelAndReset();
        cancelHandAnimation();
        state.isAiThinking = false;
        showScreen(el.screenLobby);
        MusicManager.setScene("lobby");
    });

    el.btnResultLobby.addEventListener("click", () => {
        SoundFX.playButton();
        showScreen(el.screenLobby);
        MusicManager.setScene("lobby");
    });

    el.btnResultRematch.addEventListener("click", () => {
        SoundFX.playButton();
        initGame();
        showScreen(el.screenGame);
        MusicManager.setScene("game");
    });

    el.btnBgmToggle.addEventListener("click", () => {
        const on = MusicManager.toggle();
        el.btnBgmToggle.classList.toggle("active", on);
        el.btnBgmToggle.innerHTML = `<span class="dot"></span> BGM: ${on ? "ON" : "OFF"}`;
    });

    el.btnSfxToggle.addEventListener("click", () => {
        const on = SoundFX.toggle();
        el.btnSfxToggle.classList.toggle("active", on);
        el.btnSfxToggle.innerHTML = `<span class="dot"></span> SFX: ${on ? "ON" : "OFF"}`;
        if (on) SoundFX.playButton();
    });

    // ----- 啟動 -----
    buildBoardDOM();
    MusicManager.init(el.lobbyBgmAudio, el.gameBgmAudio);
});