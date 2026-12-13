# Theorem 137: Strassen's 7-Product Matrix Multiplication & Bilinear Rank (1969)

## Overview

In 1969, Volker Strassen shattered the centuries-old belief that multiplying two $n \times n$ matrices requires $\Omega(n^3)$ arithmetic operations by exhibiting a bilinear algorithm that multiplies two $2 \times 2$ matrices using only 7 scalar multiplications instead of 8. Applying this identity recursively to $2^k \times 2^k$ block matrices reduces the scalar multiplication count from $8^k = n^3$ to $7^k = n^{\log_2 7} \approx n^{2.807}$, launching the study of fast matrix multiplication and algebraic complexity theory.

## Formalized Results (`Theorem.lean`)

1. **Base $2 \times 2$ Strassen Identity (`strassen2_eq_matMul2`)**: Proves constructively that Strassen's 7 products $M_1, \dots, M_7$ compute the exact $2 \times 2$ integer matrix product `matMul2 X Y` for all matrices `X, Y`.
2. **Recursive $2^k \times 2^k$ Block Strassen Correctness (`strassen_recursive_eq_matMul`)**: Defines recursive block matrices `MatPow k` ($2^k \times 2^k$), proves the ring distributivity laws on `MatPow k`, and proves constructively by induction on `k` that `X.strassen Y = X.mul Y` for all `k : Nat`.
3. **Sub-Cubic Multiplication Count (`strassenMulCount_eq`, `schoolbookMulCount_eq`, `strassen_strictly_fewer_muls`)**: Proves that recursive Strassen uses exactly $7^k$ scalar multiplications versus $8^k$ for schoolbook multiplication, with $7^k < 8^k$ for every $k \ge 1$.

## Proof Strategy

- Verify the $2 \times 2$ base case by expanding the 7 integer products via distributivity and linear cancellation (`omega`).
- Establish `MatPow.add_mul`, `MatPow.mul_add`, `MatPow.sub_mul`, and `MatPow.mul_sub` by structural induction on `k`.
- Prove the four block-cancellation identities (`strassen_top_left`, `strassen_top_right`, `strassen_bot_left`, `strassen_bot_right`) by entrywise recursion to `Int` and assemble `strassen_recursive_eq_matMul` completely constructively (`[propext, Quot.sound]`).
