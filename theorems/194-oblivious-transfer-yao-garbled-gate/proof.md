# Proof of Theorem 194: 1-out-of-2 Oblivious Transfer & Yao's Garbled Gate Correctness Core

## 1. Theorem Statements

We formalize Diffie–Hellman-style 1-out-of-2 OT over prime-order groups and OTP-encrypted Yao garbled gates, proving OT Correctness (`ot_correctness`), Perfect Receiver Privacy (`ot_receiver_perfect_privacy`), Sender Trapdoor Extraction (`ot_sender_trapdoor_extraction`), Yao Garbled Gate Correctness (`yao_garbled_gate_correct`), and Inactive-Row Perfect Secrecy (`yao_inactive_row_perfect_secrecy`).

## 2. Proof Architecture

- In OT, the receiver blinds `h` by `g^r` on the chosen branch so both `b=0` and `b=1` induce identical uniform distributions; in Yao's gate, XOR masking with independent wire labels decrypts the active row exactly while leaving the three inactive rows perfectly uniform.
- All definitions and proofs are self-contained in [`Theorem.lean`](Theorem.lean) using pure Lean 4 (`leanprover/lean4:v4.36.0`) with zero external dependencies, zero Mathlib, and zero `sorry`.
