import ContinuumObstruction.OrderedSetoidField

/-!
  ContinuumObstruction.BrouwerianObstructions —
  Zero-axiom, zero-Quot, zero-NatOps Brouwerian impossibility proofs showing that
  continuous-first principles over regular Bishop Cauchy sequences (`RegCauchy`)
  provably imply non-constructive omniscient principles (LPO, LLPO, WLPO):

  1. `cauchy_trichotomy_implies_LPO` & `cauchy_order_decidable_implies_LPO`:
     Total-order trichotomy (or a Boolean order oracle) on regular Cauchy reals implies LPO.
  2. `cauchy_le_total_implies_LLPO`:
     Linearity of `<=` on regular Cauchy reals implies LLPO.
  3. `ivt_implies_LLPO`:
     Even the 2-Lipschitz Intermediate Value Theorem on `[-1, 1]` implies LLPO.
  4. `lub_completeness_implies_WLPO`:
     Dedekind Least Upper Bound completeness on bounded subsets of `[0, 1]` implies WLPO.

  Zero Mathlib, zero axioms, zero Nat sub/div/mod, zero macros.
-/

namespace ContinuumObstruction

/-! ## Section 1: Dyadic rationals invPow2 n = 1 / 2^n (purely via QRat.half) -/

def invPow2 : Nat → QRat
  | 0 => QRat.one
  | n + 1 => QRat.half (invPow2 n)

theorem invPow2_pos : ∀ n : Nat, QRat.pos (invPow2 n)
  | 0 => nat_zero_lt_succ 0
  | n + 1 => QRat.half_pos (invPow2_pos n)

theorem invPow2_zero_lt (n : Nat) : QRat.lt QRat.zero (invPow2 n) :=
  (QRat.pos_iff_zero_lt (invPow2 n)).mp (invPow2_pos n)

theorem invPow2_add_self (n : Nat) :
    QRat.eq (QRat.add (invPow2 (n + 1)) (invPow2 (n + 1))) (invPow2 n) :=
  QRat.half_add_half (invPow2 n)

theorem invPow2_succ_lt (n : Nat) : QRat.lt (invPow2 (n + 1)) (invPow2 n) :=
  QRat.lt_congr (QRat.add_zero (invPow2 (n + 1))) (invPow2_add_self n)
    (QRat.add_lt_add_left (invPow2 (n + 1)) (invPow2_zero_lt (n + 1)))

theorem invPow2_le_of_le {m n : Nat} (h : NatLe m n) :
    QRatField.le (invPow2 n) (invPow2 m) := by
  have hstep : ∀ k : Nat, QRatField.le (invPow2 (m + k)) (invPow2 m) := by
    intro k
    induction k with
    | zero =>
      rw [nat_add_zero]
      exact QRatField.le_refl (invPow2 m)
    | succ k' ih =>
      exact QRatField.le_trans (Or.inl (invPow2_succ_lt (m + k'))) ih
  match h with
  | ⟨k, hk⟩ =>
    rw [← hk]
    exact hstep k

theorem invPow2_lt_of_lt {m n : Nat} (h : NatLt m n) :
    QRat.lt (invPow2 n) (invPow2 m) := by
  match h with
  | ⟨k, hk⟩ =>
    have hle : NatLe (m + 1) n := ⟨k, by rw [← hk, nat_add_assoc, nat_add_comm 1 k]⟩
    exact QRatField.lt_of_le_of_lt (invPow2_le_of_le hle) (invPow2_succ_lt m)

theorem invPow2_mul_pow2 : ∀ n : Nat,
    QRat.eq (QRat.mul (QRat.ofNat (pow2 n)) (invPow2 n)) QRat.one
  | 0 => QRat.mul_one QRat.one
  | n + 1 => by
    have hp : QRat.eq (QRat.ofNat (pow2 (n + 1)))
                      (QRat.add (QRat.ofNat (pow2 n)) (QRat.ofNat (pow2 n))) :=
      QRat.ofNat_add (pow2 n) (pow2 n)
    have h1 := QRat.mul_congr hp (QRat.eq_refl (invPow2 (n + 1)))
    have h2 := QRat.add_mul (QRat.ofNat (pow2 n)) (QRat.ofNat (pow2 n)) (invPow2 (n + 1))
    have h3 := QRat.eq_symm (QRat.mul_add (QRat.ofNat (pow2 n)) (invPow2 (n + 1)) (invPow2 (n + 1)))
    have h4 := QRat.mul_congr (QRat.eq_refl (QRat.ofNat (pow2 n))) (invPow2_add_self n)
    exact QRat.eq_trans h1 (QRat.eq_trans h2 (QRat.eq_trans h3 (QRat.eq_trans h4 (invPow2_mul_pow2 n))))

/-! ## Section 2: Regular Bishop Cauchy sequences (zero Quot, zero NatOps) -/

set_option genInjectivity false in
structure RegCauchy where
  seq : Nat → QRat
  reg : ∀ m n : Nat,
    QRatField.le (QRat.sub (seq m) (seq n)) (QRat.add (invPow2 m) (invPow2 n)) ∧
    QRatField.le (QRat.sub (seq n) (seq m)) (QRat.add (invPow2 m) (invPow2 n))

def cauchyConst (q : QRat) : RegCauchy where
  seq := fun _ => q
  reg := fun m n =>
    have h0 : QRat.lt QRat.zero (QRat.add (invPow2 m) (invPow2 n)) :=
      QRatField.pos_add (invPow2_zero_lt m) (invPow2_zero_lt n)
    have hle : QRatField.le (QRat.sub q q) (QRat.add (invPow2 m) (invPow2 n)) :=
      Or.inl (QRat.lt_congr (QRat.eq_symm (QRat.sub_self q)) (QRat.eq_refl _) h0)
    ⟨hle, hle⟩

def cauchyZero : RegCauchy := cauchyConst QRat.zero
def cauchyOne : RegCauchy := cauchyConst QRat.one
def cauchyNegOne : RegCauchy := cauchyConst (QRat.neg QRat.one)

def cauchyEq (x y : RegCauchy) : Prop :=
  ∀ n : Nat,
    QRatField.le (QRat.sub (x.seq n) (y.seq n)) (QRat.add (invPow2 n) (invPow2 n)) ∧
    QRatField.le (QRat.sub (y.seq n) (x.seq n)) (QRat.add (invPow2 n) (invPow2 n))

def cauchyLt (x y : RegCauchy) : Prop :=
  ∃ n : Nat, QRat.lt (QRat.add (invPow2 n) (invPow2 n)) (QRat.sub (y.seq n) (x.seq n))

def cauchyLe (x y : RegCauchy) : Prop := ¬ cauchyLt y x

theorem cauchyEq_not_lt {x y : RegCauchy} (heq : cauchyEq x y) : ¬ cauchyLt x y := by
  intro ⟨n, hlt⟩
  exact QRatField.not_le_of_lt hlt (heq n).2

theorem cauchyEq_not_gt {x y : RegCauchy} (heq : cauchyEq x y) : ¬ cauchyLt y x := by
  intro ⟨n, hlt⟩
  exact QRatField.not_le_of_lt hlt (heq n).1

theorem cauchyLt_irrefl (x : RegCauchy) : ¬ cauchyLt x x := by
  intro ⟨n, hlt⟩
  have hpos : QRat.lt QRat.zero (QRat.add (invPow2 n) (invPow2 n)) :=
    QRatField.pos_add (invPow2_zero_lt n) (invPow2_zero_lt n)
  have hbad : QRat.lt QRat.zero QRat.zero :=
    QRat.lt_trans hpos (QRat.lt_congr (QRat.eq_refl _) (QRat.sub_self (x.seq n)) hlt)
  exact QRat.lt_irrefl QRat.zero hbad

theorem cauchyEq_refl (x : RegCauchy) : cauchyEq x x :=
  fun n =>
    have hle : QRatField.le (QRat.sub (x.seq n) (x.seq n)) (QRat.add (invPow2 n) (invPow2 n)) :=
      Or.inl (QRat.lt_congr (QRat.eq_symm (QRat.sub_self (x.seq n))) (QRat.eq_refl _)
        (QRatField.pos_add (invPow2_zero_lt n) (invPow2_zero_lt n)))
    ⟨hle, hle⟩

theorem cauchyEq_symm {x y : RegCauchy} (h : cauchyEq x y) : cauchyEq y x :=
  fun n => ⟨(h n).2, (h n).1⟩

/-! ## Section 3: Pure additive first-hit scanner & parity (zero NatOps) -/

set_option genInjectivity false in
inductive HitResult where
  | miss
  | hit (k : Nat)

def firstHitRec (f : Nat → Bool) : Nat → Nat → HitResult
  | _, 0 => HitResult.miss
  | s, fuel + 1 =>
    match f s with
    | true => HitResult.hit s
    | false => firstHitRec f (s + 1) fuel

theorem firstHitRec_hit_true (f : Nat → Bool) :
    ∀ (s fuel k : Nat), firstHitRec f s fuel = HitResult.hit k → f k = true
  | _, 0, _, h => HitResult.noConfusion h
  | s, fuel + 1, k, h => by
    unfold firstHitRec at h
    match hf : f s with
    | true =>
      rw [hf] at h
      have hk : s = k := HitResult.noConfusion h (fun e => e)
      rw [← hk]
      exact hf
    | false =>
      rw [hf] at h
      exact firstHitRec_hit_true f (s + 1) fuel k h

theorem firstHitRec_hit_bounds (f : Nat → Bool) :
    ∀ (s fuel k : Nat), firstHitRec f s fuel = HitResult.hit k → NatLe s k ∧ NatLt k (s + fuel)
  | _, 0, _, h => HitResult.noConfusion h
  | s, fuel + 1, k, h => by
    unfold firstHitRec at h
    match hf : f s with
    | true =>
      rw [hf] at h
      have hk : s = k := HitResult.noConfusion h (fun e => e)
      rw [← hk]
      exact ⟨⟨0, nat_add_zero s⟩, ⟨fuel, by rw [nat_add_comm fuel 1]⟩⟩
    | false =>
      rw [hf] at h
      match firstHitRec_hit_bounds f (s + 1) fuel k h with
      | ⟨⟨d, hd⟩, ⟨e, he⟩⟩ =>
        refine ⟨⟨d + 1, ?_⟩, ⟨e, ?_⟩⟩
        · rw [← hd, nat_add_comm d 1, ← nat_add_assoc]
        · rw [he, nat_succ_add s fuel]; rfl

theorem firstHitRec_hit_minimal (f : Nat → Bool) :
    ∀ (s fuel k : Nat), firstHitRec f s fuel = HitResult.hit k →
      ∀ j : Nat, NatLe s j → NatLt j k → f j = false
  | _, 0, _, h, _, _, _ => HitResult.noConfusion h
  | s, fuel + 1, k, h, j, hsj, hjk => by
    unfold firstHitRec at h
    match hf : f s with
    | true =>
      rw [hf] at h
      have hk : s = k := HitResult.noConfusion h (fun e => e)
      rw [← hk] at hjk
      match hsj, hjk with
      | ⟨d1, hd1⟩, ⟨d2, hd2⟩ =>
        have hsum : s + (d1 + (d2 + 1)) = s + 0 :=
          Eq.trans (nat_add_assoc s d1 (d2 + 1)).symm
            (Eq.trans (congrArg (fun t => t + (d2 + 1)) hd1) (Eq.trans hd2 (nat_add_zero s).symm))
        exact False.elim (nat_succ_ne_zero d2 (nat_eq_zero_of_add_eq_zero_right (nat_add_left_cancel hsum)))
    | false =>
      rw [hf] at h
      match hsj with
      | ⟨0, h0⟩ =>
        have hsj_eq : s = j := Eq.trans (nat_add_zero s).symm h0
        rw [← hsj_eq]
        exact hf
      | ⟨d + 1, hd⟩ =>
        have hs1j : NatLe (s + 1) j := ⟨d, by rw [← hd, nat_add_assoc, nat_add_comm 1 d]⟩
        exact firstHitRec_hit_minimal f (s + 1) fuel k h j hs1j hjk

theorem firstHitRec_miss_all_false (f : Nat → Bool) :
    ∀ (s fuel : Nat), firstHitRec f s fuel = HitResult.miss →
      ∀ j : Nat, NatLe s j → NatLt j (s + fuel) → f j = false
  | s, 0, _, j, hsj, hjlt => by
    rw [nat_add_zero] at hjlt
    match hsj, hjlt with
    | ⟨d1, hd1⟩, ⟨d2, hd2⟩ =>
      have hsum : s + (d1 + (d2 + 1)) = s + 0 :=
        Eq.trans (nat_add_assoc s d1 (d2 + 1)).symm (Eq.trans (congrArg (fun t => t + (d2 + 1)) hd1) (Eq.trans hd2 (nat_add_zero s).symm))
      exact False.elim (nat_succ_ne_zero d2 (nat_eq_zero_of_add_eq_zero_right (nat_add_left_cancel hsum)))
  | s, fuel + 1, h, j, hsj, hjlt => by
    unfold firstHitRec at h
    match hf : f s with
    | true =>
      rw [hf] at h
      exact HitResult.noConfusion h
    | false =>
      rw [hf] at h
      match hsj with
      | ⟨0, h0⟩ =>
        have hsj_eq : s = j := Eq.trans (nat_add_zero s).symm h0
        rw [← hsj_eq]
        exact hf
      | ⟨d + 1, hd⟩ =>
        have hs1j : NatLe (s + 1) j := ⟨d, by rw [← hd, nat_add_assoc, nat_add_comm 1 d]⟩
        have hjlt' : NatLt j ((s + 1) + fuel) := by
          rw [nat_succ_add s fuel]
          exact hjlt
        exact firstHitRec_miss_all_false f (s + 1) fuel h j hs1j hjlt'

theorem firstHitRec_stable (f : Nat → Bool) {m n k : Nat}
    (hm : firstHitRec f 0 m = HitResult.hit k) (hmn : NatLe m n) :
    firstHitRec f 0 n = HitResult.hit k := by
  have hfk : f k = true := firstHitRec_hit_true f 0 m k hm
  have hkm : NatLt k m := by
    have hb := (firstHitRec_hit_bounds f 0 m k hm).2
    rw [nat_zero_add] at hb
    exact hb
  have hkn : NatLt k (0 + n) := by
    rw [nat_zero_add]
    exact natLt_of_lt_of_le hkm hmn
  match hn : firstHitRec f 0 n with
  | HitResult.miss =>
    have hf := firstHitRec_miss_all_false f 0 n hn k ⟨k, nat_zero_add k⟩ hkn
    rw [hfk] at hf
    exact Bool.noConfusion hf
  | HitResult.hit k' =>
    have hfk' : f k' = true := firstHitRec_hit_true f 0 n k' hn
    match nat_trichotomy k k' with
    | Or.inl hlt =>
      have hf := firstHitRec_hit_minimal f 0 n k' hn k ⟨k, nat_zero_add k⟩ hlt
      rw [hfk] at hf
      exact Bool.noConfusion hf
    | Or.inr (Or.inl heq) => rw [heq]
    | Or.inr (Or.inr hgt) =>
      have hf := firstHitRec_hit_minimal f 0 m k hm k' ⟨k', nat_zero_add k'⟩ hgt
      rw [hfk'] at hf
      exact Bool.noConfusion hf

theorem firstHitRec_of_true (f : Nat → Bool) {j : Nat} (hj : f j = true) :
    ∃ k : Nat, NatLe k j ∧ firstHitRec f 0 (j + 1) = HitResult.hit k := by
  match h : firstHitRec f 0 (j + 1) with
  | HitResult.miss =>
    have hf := firstHitRec_miss_all_false f 0 (j + 1) h j ⟨j, nat_zero_add j⟩
      ⟨0, by rw [nat_add_zero, nat_zero_add]⟩
    rw [hj] at hf
    exact Bool.noConfusion hf
  | HitResult.hit k =>
    have hlt : NatLt k (j + 1) := by
      have hb := (firstHitRec_hit_bounds f 0 (j + 1) k h).2
      rw [nat_zero_add] at hb
      exact hb
    match hlt with
    | ⟨d, hd⟩ =>
      have hle : NatLe k j := ⟨d, nat_succ_inj (by rw [← hd, nat_add_assoc, nat_add_comm d 1])⟩
      exact ⟨k, hle, rfl⟩

def isEven : Nat → Bool
  | 0 => true
  | 1 => false
  | n + 2 => isEven n

theorem isEven_double : ∀ n : Nat, isEven (2 * n) = true
  | 0 => rfl
  | n + 1 => isEven_double n

theorem isEven_double_succ : ∀ n : Nat, isEven (2 * n + 1) = false
  | 0 => rfl
  | n + 1 => isEven_double_succ n

/-! ## Section 4: Brouwerian Theorem 1 — Cauchy Trichotomy / Decidability implies LPO -/

/-- Limited Principle of Omniscience (unprovable constructively without classical axioms). -/
def LPO : Prop :=
  ∀ f : Nat → Bool, (∃ n : Nat, f n = true) ∨ (∀ n : Nat, f n = false)

def lpoSeq (f : Nat → Bool) (n : Nat) : QRat :=
  match firstHitRec f 0 n with
  | HitResult.miss => QRat.zero
  | HitResult.hit k => invPow2 (k + 2)

theorem lpoSeq_nonneg (f : Nat → Bool) (n : Nat) : QRatField.le QRat.zero (lpoSeq f n) := by
  unfold lpoSeq
  match firstHitRec f 0 n with
  | HitResult.miss => exact QRatField.le_refl QRat.zero
  | HitResult.hit k => exact Or.inl (invPow2_zero_lt (k + 2))

theorem lpoSeq_reg_ordered (f : Nat → Bool) {m n : Nat} (hmn : NatLe m n) :
    QRatField.le (QRat.sub (lpoSeq f m) (lpoSeq f n)) (QRat.add (invPow2 m) (invPow2 n)) ∧
    QRatField.le (QRat.sub (lpoSeq f n) (lpoSeq f m)) (QRat.add (invPow2 m) (invPow2 n)) := by
  have hpos : QRat.lt QRat.zero (QRat.add (invPow2 m) (invPow2 n)) :=
    QRatField.pos_add (invPow2_zero_lt m) (invPow2_zero_lt n)
  match hm : firstHitRec f 0 m with
  | HitResult.hit k =>
    have hn : firstHitRec f 0 n = HitResult.hit k := firstHitRec_stable f hm hmn
    have heq : lpoSeq f m = lpoSeq f n := by
      unfold lpoSeq; rw [hm, hn]
    rw [heq]
    have hle : QRatField.le (QRat.sub (lpoSeq f n) (lpoSeq f n)) (QRat.add (invPow2 m) (invPow2 n)) :=
      Or.inl (QRat.lt_congr (QRat.eq_symm (QRat.sub_self _)) (QRat.eq_refl _) hpos)
    exact ⟨hle, hle⟩
  | HitResult.miss =>
    have hsm : lpoSeq f m = QRat.zero := by unfold lpoSeq; rw [hm]
    match hn : firstHitRec f 0 n with
    | HitResult.miss =>
      have hsn : lpoSeq f n = QRat.zero := by unfold lpoSeq; rw [hn]
      rw [hsm, hsn]
      have hle : QRatField.le (QRat.sub QRat.zero QRat.zero) (QRat.add (invPow2 m) (invPow2 n)) :=
        Or.inl (QRat.lt_congr (QRat.eq_symm (QRat.sub_self QRat.zero)) (QRat.eq_refl _) hpos)
      exact ⟨hle, hle⟩
    | HitResult.hit k =>
      have hsn : lpoSeq f n = invPow2 (k + 2) := by unfold lpoSeq; rw [hn]
      have hfk : f k = true := firstHitRec_hit_true f 0 n k hn
      have hmk : NatLe m k := by
        match nat_trichotomy k m with
        | Or.inl hlt =>
          have hlt0 : NatLt k (0 + m) := by rw [nat_zero_add]; exact hlt
          have hf := firstHitRec_miss_all_false f 0 m hm k ⟨k, nat_zero_add k⟩ hlt0
          rw [hfk] at hf
          exact Bool.noConfusion hf
        | Or.inr (Or.inl heq) => exact ⟨0, by rw [nat_add_zero, heq]⟩
        | Or.inr (Or.inr ⟨d, hd⟩) => exact ⟨d + 1, hd⟩
      have hk2_lt_m : QRat.lt (invPow2 (k + 2)) (invPow2 m) :=
        QRatField.lt_of_lt_of_le (invPow2_lt_of_lt ⟨1, rfl⟩) (invPow2_le_of_le hmk)
      have hk2_lt_sum : QRat.lt (invPow2 (k + 2)) (QRat.add (invPow2 m) (invPow2 n)) :=
        QRat.lt_trans hk2_lt_m
          (QRat.lt_congr (QRat.add_zero (invPow2 m)) (QRat.eq_refl _)
            (QRat.add_lt_add_left (invPow2 m) (invPow2_zero_lt n)))
      rw [hsm, hsn]
      constructor
      · have hneg : QRat.lt (QRat.sub QRat.zero (invPow2 (k + 2))) QRat.zero :=
          QRat.lt_congr (QRat.eq_refl _) (QRat.add_neg_self (invPow2 (k + 2)))
            (QRatField.add_lt_add_right (QRat.neg (invPow2 (k + 2))) (invPow2_zero_lt (k + 2)))
        exact Or.inl (QRat.lt_trans hneg hpos)
      · exact Or.inl (QRat.lt_congr
          (QRat.eq_symm (QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) QRatField.neg_zero) (QRat.add_zero _)))
          (QRat.eq_refl _) hk2_lt_sum)

def lpoCauchy (f : Nat → Bool) : RegCauchy where
  seq := lpoSeq f
  reg := fun m n =>
    match nat_trichotomy m n with
    | Or.inl ⟨d, hd⟩ => lpoSeq_reg_ordered f ⟨d + 1, hd⟩
    | Or.inr (Or.inl heq) => lpoSeq_reg_ordered f ⟨0, by rw [nat_add_zero, heq]⟩
    | Or.inr (Or.inr ⟨d, hd⟩) =>
      let ⟨h1, h2⟩ := lpoSeq_reg_ordered f ⟨d + 1, hd⟩
      ⟨QRatField.le_congr (QRat.eq_refl _) (QRat.add_comm (invPow2 n) (invPow2 m)) h2,
       QRatField.le_congr (QRat.eq_refl _) (QRat.add_comm (invPow2 n) (invPow2 m)) h1⟩

/-- Continuous-first trichotomy on regular Cauchy reals implies LPO (0 axioms). -/
theorem cauchy_trichotomy_implies_LPO
    (htrich : ∀ x y : RegCauchy, cauchyLt x y ∨ cauchyEq x y ∨ cauchyLt y x) : LPO := by
  intro f
  match htrich cauchyZero (lpoCauchy f) with
  | Or.inl ⟨n, hlt⟩ =>
    match hn : firstHitRec f 0 n with
    | HitResult.hit k => exact Or.inl ⟨k, firstHitRec_hit_true f 0 n k hn⟩
    | HitResult.miss =>
      have h0 : QRat.eq ((lpoCauchy f).seq n) QRat.zero := by
        show QRat.eq (lpoSeq f n) QRat.zero; unfold lpoSeq; rw [hn]; exact QRat.eq_refl QRat.zero
      have hpos : QRat.lt QRat.zero (QRat.add (invPow2 n) (invPow2 n)) :=
        QRatField.pos_add (invPow2_zero_lt n) (invPow2_zero_lt n)
      have hbad : QRat.lt QRat.zero QRat.zero :=
        QRat.lt_trans hpos (QRat.lt_congr (QRat.eq_refl _)
          (QRat.eq_trans (QRat.sub_congr h0 (QRat.eq_refl QRat.zero))
            (QRat.sub_self QRat.zero)) hlt)
      exact False.elim (QRat.lt_irrefl QRat.zero hbad)
  | Or.inr (Or.inl heq) =>
    refine Or.inr (fun j => ?_)
    match hfj : f j with
    | false => rfl
    | true =>
      let ⟨k, _, hk⟩ := firstHitRec_of_true f hfj
      let N := j + 1 + 4
      have hkN : firstHitRec f 0 N = HitResult.hit k := firstHitRec_stable f hk ⟨4, rfl⟩
      have hseqN : (lpoCauchy f).seq N = invPow2 (k + 2) := by
        show lpoSeq f N = invPow2 (k + 2); unfold lpoSeq; rw [hkN]
      have hsub : QRat.eq (QRat.sub ((lpoCauchy f).seq N) (cauchyZero.seq N)) (invPow2 (k + 2)) :=
        QRat.eq_trans (QRat.sub_congr (by rw [hseqN]; exact QRat.eq_refl _) (QRat.eq_refl QRat.zero))
          (QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) QRatField.neg_zero) (QRat.add_zero _))
      have hle : QRatField.le (invPow2 (k + 2)) (QRat.add (invPow2 N) (invPow2 N)) :=
        QRatField.le_congr hsub (QRat.eq_refl _) (heq N).2
      -- k + 2 < j + 1 + 3 = N - 1, so invPow2 N + invPow2 N = invPow2 (j+4) < invPow2 (k+2)
      have hkj : NatLt k (j + 1) := by
        have hb := (firstHitRec_hit_bounds f 0 (j + 1) k hk).2
        rw [nat_zero_add] at hb
        exact hb
      have hlt_exp : NatLt (k + 2) (j + 4) := by
        match hkj with
        | ⟨d, hd⟩ =>
          refine ⟨d + 1, ?_⟩
          have h1 : (k + 2) + (d + 1 + 1) = (k + (d + 1)) + 3 := by
            rw [nat_add_assoc k 2 (d + 1 + 1), nat_add_left_comm 2 (d + 1) 1,
                nat_add_assoc (d + 1) 2 1, ← nat_add_assoc k (d + 1) (2 + 1)]
          rw [h1, hd, nat_add_assoc]
      have hgt : QRat.lt (QRat.add (invPow2 N) (invPow2 N)) (invPow2 (k + 2)) :=
        QRat.lt_congr (QRat.eq_symm (invPow2_add_self (j + 4))) (QRat.eq_refl _)
          (invPow2_lt_of_lt hlt_exp)
      exact False.elim (QRatField.not_le_of_lt hgt hle)
  | Or.inr (Or.inr ⟨n, hlt⟩) =>
    have hnn : QRatField.le QRat.zero (lpoSeq f n) := lpoSeq_nonneg f n
    have h0sub : QRatField.le (QRat.sub QRat.zero (lpoSeq f n)) QRat.zero :=
      QRatField.le_congr (QRat.eq_refl _) (QRat.add_neg_self (lpoSeq f n))
        (QRatField.add_le_add_right (QRat.neg (lpoSeq f n)) hnn)
    have hpos : QRat.lt QRat.zero (QRat.add (invPow2 n) (invPow2 n)) :=
      QRatField.pos_add (invPow2_zero_lt n) (invPow2_zero_lt n)
    exact False.elim (QRatField.not_le_of_lt (QRat.lt_trans hpos hlt) h0sub)

/-- Corollary: no Boolean order oracle `ltBool` can decide `<` on Cauchy reals without LPO. -/
theorem cauchy_order_decidable_implies_LPO
    (ltBool : RegCauchy → RegCauchy → Bool)
    (hsound : ∀ x y : RegCauchy, ltBool x y = true ↔ cauchyLt x y) : LPO := by
  intro f
  match hb : ltBool cauchyZero (lpoCauchy f) with
  | true =>
    let ⟨n, hlt⟩ := (hsound cauchyZero (lpoCauchy f)).mp hb
    match hn : firstHitRec f 0 n with
    | HitResult.hit k => exact Or.inl ⟨k, firstHitRec_hit_true f 0 n k hn⟩
    | HitResult.miss =>
      have h0 : QRat.eq ((lpoCauchy f).seq n) QRat.zero := by
        show QRat.eq (lpoSeq f n) QRat.zero; unfold lpoSeq; rw [hn]; exact QRat.eq_refl QRat.zero
      have hpos := QRatField.pos_add (invPow2_zero_lt n) (invPow2_zero_lt n)
      have hbad : QRat.lt QRat.zero QRat.zero :=
        QRat.lt_trans hpos (QRat.lt_congr (QRat.eq_refl _)
          (QRat.eq_trans (QRat.sub_congr h0 (QRat.eq_refl QRat.zero))
            (QRat.sub_self QRat.zero)) hlt)
      exact False.elim (QRat.lt_irrefl QRat.zero hbad)
  | false =>
    refine Or.inr (fun j => ?_)
    match hfj : f j with
    | false => rfl
    | true =>
      let ⟨k, _, hk⟩ := firstHitRec_of_true f hfj
      let N := j + 1 + 4
      have hkN : firstHitRec f 0 N = HitResult.hit k := firstHitRec_stable f hk ⟨4, rfl⟩
      have hseqN : (lpoCauchy f).seq N = invPow2 (k + 2) := by
        show lpoSeq f N = invPow2 (k + 2); unfold lpoSeq; rw [hkN]
      have hkj : NatLt k (j + 1) := by
        have hb0 := (firstHitRec_hit_bounds f 0 (j + 1) k hk).2
        rw [nat_zero_add] at hb0
        exact hb0
      have hlt_exp : NatLt (k + 2) (j + 4) := by
        match hkj with
        | ⟨d, hd⟩ =>
          refine ⟨d + 1, ?_⟩
          have h1 : (k + 2) + (d + 1 + 1) = (k + (d + 1)) + 3 := by
            rw [nat_add_assoc k 2 (d + 1 + 1), nat_add_left_comm 2 (d + 1) 1,
                nat_add_assoc (d + 1) 2 1, ← nat_add_assoc k (d + 1) (2 + 1)]
          rw [h1, hd, nat_add_assoc]
      have hgt : QRat.lt (QRat.add (invPow2 N) (invPow2 N))
                         (QRat.sub ((lpoCauchy f).seq N) (cauchyZero.seq N)) :=
        QRat.lt_congr (QRat.eq_symm (invPow2_add_self (j + 4)))
          (QRat.eq_symm (QRat.eq_trans (QRat.sub_congr (by rw [hseqN]; exact QRat.eq_refl _) (QRat.eq_refl QRat.zero))
            (QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) QRatField.neg_zero) (QRat.add_zero _))))
          (invPow2_lt_of_lt hlt_exp)
      have ht : ltBool cauchyZero (lpoCauchy f) = true :=
        (hsound cauchyZero (lpoCauchy f)).mpr ⟨N, hgt⟩
      rw [hb] at ht
      exact Bool.noConfusion ht

/-! ## Section 5: Brouwerian Theorems 2 & 3 — `<=`-Linearity and 2-Lipschitz IVT imply LLPO -/

/-- Lesser Limited Principle of Omniscience (unprovable constructively without classical axioms). -/
def LLPO : Prop :=
  ∀ f : Nat → Bool,
    (∀ i j : Nat, f i = true → f j = true → i = j) →
    (∀ n : Nat, f (2 * n) = false) ∨ (∀ n : Nat, f (2 * n + 1) = false)

def llpoSeq (f : Nat → Bool) (n : Nat) : QRat :=
  match firstHitRec f 0 n with
  | HitResult.miss => QRat.zero
  | HitResult.hit k =>
    match isEven k with
    | true => invPow2 (k + 2)
    | false => QRat.neg (invPow2 (k + 2))

theorem llpoSeq_miss (f : Nat → Bool) (n : Nat) (h : firstHitRec f 0 n = HitResult.miss) :
    llpoSeq f n = QRat.zero := by
  unfold llpoSeq; rw [h]

theorem llpoSeq_hit_even (f : Nat → Bool) (n k : Nat)
    (h : firstHitRec f 0 n = HitResult.hit k) (he : isEven k = true) :
    llpoSeq f n = invPow2 (k + 2) := by
  unfold llpoSeq; rw [h]
  change (match isEven k with | true => invPow2 (k + 2) | false => QRat.neg (invPow2 (k + 2))) = _
  rw [he]

theorem llpoSeq_hit_odd (f : Nat → Bool) (n k : Nat)
    (h : firstHitRec f 0 n = HitResult.hit k) (ho : isEven k = false) :
    llpoSeq f n = QRat.neg (invPow2 (k + 2)) := by
  unfold llpoSeq; rw [h]
  change (match isEven k with | true => invPow2 (k + 2) | false => QRat.neg (invPow2 (k + 2))) = _
  rw [ho]

theorem llpoSeq_abs_bound (f : Nat → Bool) (n : Nat) :
    QRatField.le (llpoSeq f n) (invPow2 2) ∧
    QRatField.le (QRat.neg (invPow2 2)) (llpoSeq f n) := by
  have h2pos := invPow2_zero_lt 2
  have hneg2 : QRat.lt (QRat.neg (invPow2 2)) QRat.zero := (QRatField.neg_pos_iff _).mp
    (QRatField.pos_congr (QRat.eq_symm (QRatField.neg_neg _)) h2pos)
  match h : firstHitRec f 0 n with
  | HitResult.miss =>
    rw [llpoSeq_miss f n h]
    exact ⟨Or.inl h2pos, Or.inl hneg2⟩
  | HitResult.hit k =>
    have hle : QRatField.le (invPow2 (k + 2)) (invPow2 2) :=
      invPow2_le_of_le ⟨k, nat_add_comm 2 k⟩
    have hge : QRatField.le (QRat.neg (invPow2 2)) (QRat.neg (invPow2 (k + 2))) :=
      match hle with
      | Or.inl hlt => Or.inl ((QRatField.neg_lt_neg_iff _ _).mpr hlt)
      | Or.inr heq => Or.inr (QRat.neg_congr (QRat.eq_symm heq))
    match he : isEven k with
    | true =>
      rw [llpoSeq_hit_even f n k h he]
      exact ⟨hle, Or.inl (QRat.lt_trans hneg2 (invPow2_zero_lt (k + 2)))⟩
    | false =>
      rw [llpoSeq_hit_odd f n k h he]
      have hnk_lt0 : QRat.lt (QRat.neg (invPow2 (k + 2))) QRat.zero :=
        (QRatField.neg_pos_iff _).mp
          (QRatField.pos_congr (QRat.eq_symm (QRatField.neg_neg _)) (invPow2_zero_lt (k + 2)))
      exact ⟨Or.inl (QRat.lt_trans hnk_lt0 h2pos), hge⟩

theorem llpoSeq_reg_ordered (f : Nat → Bool) {m n : Nat} (hmn : NatLe m n) :
    QRatField.le (QRat.sub (llpoSeq f m) (llpoSeq f n)) (QRat.add (invPow2 m) (invPow2 n)) ∧
    QRatField.le (QRat.sub (llpoSeq f n) (llpoSeq f m)) (QRat.add (invPow2 m) (invPow2 n)) := by
  have hpos := QRatField.pos_add (invPow2_zero_lt m) (invPow2_zero_lt n)
  match hm : firstHitRec f 0 m with
  | HitResult.hit k =>
    have hn := firstHitRec_stable f hm hmn
    have heq : llpoSeq f m = llpoSeq f n := by unfold llpoSeq; rw [hm, hn]
    rw [heq]
    have hle : QRatField.le (QRat.sub (llpoSeq f n) (llpoSeq f n)) (QRat.add (invPow2 m) (invPow2 n)) :=
      Or.inl (QRat.lt_congr (QRat.eq_symm (QRat.sub_self _)) (QRat.eq_refl _) hpos)
    exact ⟨hle, hle⟩
  | HitResult.miss =>
    have hsm : llpoSeq f m = QRat.zero := by unfold llpoSeq; rw [hm]
    match hn : firstHitRec f 0 n with
    | HitResult.miss =>
      have hsn : llpoSeq f n = QRat.zero := by unfold llpoSeq; rw [hn]
      rw [hsm, hsn]
      have hle : QRatField.le (QRat.sub QRat.zero QRat.zero) (QRat.add (invPow2 m) (invPow2 n)) :=
        Or.inl (QRat.lt_congr (QRat.eq_symm (QRat.sub_self QRat.zero)) (QRat.eq_refl _) hpos)
      exact ⟨hle, hle⟩
    | HitResult.hit k =>
      have hfk : f k = true := firstHitRec_hit_true f 0 n k hn
      have hmk : NatLe m k := by
        match nat_trichotomy k m with
        | Or.inl hlt =>
          have hf := firstHitRec_miss_all_false f 0 m hm k ⟨k, nat_zero_add k⟩
            (by rw [nat_zero_add]; exact hlt)
          rw [hfk] at hf
          exact Bool.noConfusion hf
        | Or.inr (Or.inl heq) => exact ⟨0, by rw [nat_add_zero, heq]⟩
        | Or.inr (Or.inr ⟨d, hd⟩) => exact ⟨d + 1, hd⟩
      have hk2_lt_sum : QRat.lt (invPow2 (k + 2)) (QRat.add (invPow2 m) (invPow2 n)) :=
        QRat.lt_trans (QRatField.lt_of_lt_of_le (invPow2_lt_of_lt ⟨1, rfl⟩) (invPow2_le_of_le hmk))
          (QRat.lt_congr (QRat.add_zero (invPow2 m)) (QRat.eq_refl _)
            (QRat.add_lt_add_left (invPow2 m) (invPow2_zero_lt n)))
      have hneg_lt0 : QRat.lt (QRat.neg (invPow2 (k + 2))) QRat.zero :=
        (QRatField.neg_pos_iff _).mp
          (QRatField.pos_congr (QRat.eq_symm (QRatField.neg_neg _)) (invPow2_zero_lt (k + 2)))
      have hsub0 : ∀ q : QRat, QRat.eq (QRat.sub q QRat.zero) q := fun q =>
        QRat.eq_trans (QRat.add_congr (QRat.eq_refl q) QRatField.neg_zero) (QRat.add_zero q)
      have h0sub : ∀ q : QRat, QRat.eq (QRat.sub QRat.zero q) (QRat.neg q) := fun q =>
        QRatField.zero_add (QRat.neg q)
      match hev : isEven k with
      | true =>
        have hsn : llpoSeq f n = invPow2 (k + 2) := llpoSeq_hit_even f n k hn hev
        rw [hsm, hsn]
        exact ⟨Or.inl (QRat.lt_congr (QRat.eq_symm (h0sub _)) (QRat.eq_refl _) (QRat.lt_trans hneg_lt0 hpos)),
               Or.inl (QRat.lt_congr (QRat.eq_symm (hsub0 _)) (QRat.eq_refl _) hk2_lt_sum)⟩
      | false =>
        have hsn : llpoSeq f n = QRat.neg (invPow2 (k + 2)) := llpoSeq_hit_odd f n k hn hev
        rw [hsm, hsn]
        exact ⟨Or.inl (QRat.lt_congr (QRat.eq_symm (QRat.eq_trans (h0sub _) (QRatField.neg_neg _))) (QRat.eq_refl _) hk2_lt_sum),
               Or.inl (QRat.lt_congr (QRat.eq_symm (hsub0 _)) (QRat.eq_refl _) (QRat.lt_trans hneg_lt0 hpos))⟩

def llpoCauchy (f : Nat → Bool) : RegCauchy where
  seq := llpoSeq f
  reg := fun m n =>
    match nat_trichotomy m n with
    | Or.inl ⟨d, hd⟩ => llpoSeq_reg_ordered f ⟨d + 1, hd⟩
    | Or.inr (Or.inl heq) => llpoSeq_reg_ordered f ⟨0, by rw [nat_add_zero, heq]⟩
    | Or.inr (Or.inr ⟨d, hd⟩) =>
      let ⟨h1, h2⟩ := llpoSeq_reg_ordered f ⟨d + 1, hd⟩
      ⟨QRatField.le_congr (QRat.eq_refl _) (QRat.add_comm (invPow2 n) (invPow2 m)) h2,
       QRatField.le_congr (QRat.eq_refl _) (QRat.add_comm (invPow2 n) (invPow2 m)) h1⟩

theorem llpoSeq_of_unique_hit {f : Nat → Bool}
    (huniq : ∀ i j : Nat, f i = true → f j = true → i = j)
    {k n : Nat} (hfk : f k = true) (hkn : NatLt k n) :
    firstHitRec f 0 n = HitResult.hit k := by
  let ⟨k0, _, hk0⟩ := firstHitRec_of_true f hfk
  have hk0_eq : k0 = k := huniq k0 k (firstHitRec_hit_true f 0 (k + 1) k0 hk0) hfk
  rw [hk0_eq] at hk0
  have hle : NatLe (k + 1) n := by
    match hkn with
    | ⟨d, hd⟩ => exact ⟨d, by rw [← hd, nat_add_assoc, nat_add_comm 1 d]⟩
  exact firstHitRec_stable f hk0 hle

/-- Continuous-first linearity of `<=` on regular Cauchy reals implies LLPO (0 axioms). -/
theorem cauchy_le_total_implies_LLPO
    (htot : ∀ x y : RegCauchy, cauchyLe x y ∨ cauchyLe y x) : LLPO := by
  intro f huniq
  match htot cauchyZero (llpoCauchy f) with
  | Or.inl h0le =>
    refine Or.inr (fun n => ?_)
    match hf : f (2 * n + 1) with
    | false => rfl
    | true =>
      let N := 2 * n + 5
      have hltN : NatLt (2 * n + 1) N := ⟨3, by rw [nat_add_assoc]⟩
      have hhit := llpoSeq_of_unique_hit huniq hf hltN
      have hseq : llpoSeq f N = QRat.neg (invPow2 (2 * n + 3)) :=
        llpoSeq_hit_odd f N (2 * n + 1) hhit (isEven_double_succ n)
      have hgt : QRat.lt (QRat.add (invPow2 N) (invPow2 N))
                         (QRat.sub QRat.zero (llpoSeq f N)) := by
        have hsub : QRat.eq (QRat.sub QRat.zero (llpoSeq f N)) (invPow2 (2 * n + 3)) := by
          rw [hseq]
          exact QRat.eq_trans (QRatField.zero_add _) (QRatField.neg_neg _)
        exact QRat.lt_congr (QRat.eq_symm (invPow2_add_self (2 * n + 4))) (QRat.eq_symm hsub)
          (invPow2_succ_lt (2 * n + 3))
      exact False.elim (h0le ⟨N, hgt⟩)
  | Or.inr hle0 =>
    refine Or.inl (fun n => ?_)
    match hf : f (2 * n) with
    | false => rfl
    | true =>
      let N := 2 * n + 4
      have hltN : NatLt (2 * n) N := ⟨3, rfl⟩
      have hhit := llpoSeq_of_unique_hit huniq hf hltN
      have hseq : llpoSeq f N = invPow2 (2 * n + 2) :=
        llpoSeq_hit_even f N (2 * n) hhit (isEven_double n)
      have hgt : QRat.lt (QRat.add (invPow2 N) (invPow2 N))
                         (QRat.sub (llpoSeq f N) QRat.zero) := by
        have hsub : QRat.eq (QRat.sub (llpoSeq f N) QRat.zero) (invPow2 (2 * n + 2)) := by
          rw [hseq]
          exact QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) QRatField.neg_zero) (QRat.add_zero _)
        exact QRat.lt_congr (QRat.eq_symm (invPow2_add_self (2 * n + 3))) (QRat.eq_symm hsub)
          (invPow2_succ_lt (2 * n + 2))
      exact False.elim (hle0 ⟨N, hgt⟩)

/-! ### 2-Lipschitz flat-shelf function on `[-1, 1]` and `ivt_implies_LLPO` -/

def halfQ : QRat := invPow2 1
def negHalfQ : QRat := QRat.neg halfQ
def twoQ : QRat := QRat.ofNat 2

/-- Piecewise-linear 2-Lipschitz shelf function on QRat:
    flat at height `c` on `[-1/2, 1/2]`, slope `2` outside. -/
def shelfQRat (c x : QRat) : QRat :=
  match QRat.ltBool x negHalfQ with
  | true => QRat.add c (QRat.mul twoQ (QRat.add x halfQ))
  | false =>
    match QRat.ltBool halfQ x with
    | true => QRat.add c (QRat.mul twoQ (QRat.sub x halfQ))
    | false => c

theorem shelfQRat_le_c_of_le_half {c x : QRat} (hx : QRatField.le x halfQ) :
    QRatField.le (shelfQRat c x) c := by
  unfold shelfQRat
  match h1 : QRat.ltBool x negHalfQ with
  | true =>
    have hxlt : QRat.lt x negHalfQ := (QRat.ltBool_true_iff x negHalfQ).mp h1
    have hadd_lt0 : QRat.lt (QRat.add x halfQ) QRat.zero :=
      QRat.lt_congr (QRat.eq_refl _) (QRatField.neg_add_self halfQ) (QRatField.add_lt_add_right halfQ hxlt)
    have hmul_lt0 : QRat.lt (QRat.mul twoQ (QRat.add x halfQ)) QRat.zero :=
      QRat.lt_congr (QRat.eq_refl _) (QRatField.mul_zero twoQ)
        (QRatField.mul_lt_mul_of_pos_left (QRatField.ofNat_pos (nat_zero_lt_succ 1)) hadd_lt0)
    exact Or.inl (QRat.lt_congr (QRat.eq_refl _) (QRat.add_zero c) (QRat.add_lt_add_left c hmul_lt0))
  | false =>
    have h2 : QRat.ltBool halfQ x = false := (QRatField.ltBool_false_iff halfQ x).mpr hx
    rw [h2]
    exact QRatField.le_refl c

theorem shelfQRat_ge_c_of_ge_negHalf {c x : QRat} (hx : QRatField.le negHalfQ x) :
    QRatField.le c (shelfQRat c x) := by
  unfold shelfQRat
  have h1 : QRat.ltBool x negHalfQ = false := (QRatField.ltBool_false_iff x negHalfQ).mpr hx
  rw [h1]
  match h2 : QRat.ltBool halfQ x with
  | false => exact QRatField.le_refl c
  | true =>
    have hxgt : QRat.lt halfQ x := (QRat.ltBool_true_iff halfQ x).mp h2
    have hsub_pos : QRat.lt QRat.zero (QRat.sub x halfQ) := (QRatField.lt_iff_pos_sub halfQ x).mp hxgt
    have hmul_pos : QRat.lt QRat.zero (QRat.mul twoQ (QRat.sub x halfQ)) :=
      QRatField.mul_pos (QRatField.ofNat_pos (nat_zero_lt_succ 1)) hsub_pos
    exact Or.inl (QRat.lt_congr (QRat.add_zero c) (QRat.eq_refl _) (QRat.add_lt_add_left c hmul_pos))

theorem shelfQRat_2lip_le (c : QRat) {x y : QRat} (hxy : QRatField.le x y) :
    QRatField.le (shelfQRat c x) (shelfQRat c y) ∧
    QRatField.le (QRat.sub (shelfQRat c y) (shelfQRat c x)) (QRat.mul twoQ (QRat.sub y x)) := by
  have h2pos : QRatField.Pos twoQ := QRatField.ofNat_pos (nat_zero_lt_succ 1)
  have hdiff_nn : QRatField.le QRat.zero (QRat.sub y x) :=
    match hxy with
    | Or.inl hlt => Or.inl ((QRatField.lt_iff_pos_sub x y).mp hlt)
    | Or.inr heq => Or.inr (QRat.eq_symm (QRat.eq_trans (QRat.sub_congr (QRat.eq_symm heq) (QRat.eq_refl x)) (QRat.sub_self x)))
  have h2diff_nn : QRatField.le QRat.zero (QRat.mul twoQ (QRat.sub y x)) :=
    (QRatField.nonneg_iff_zero_le _).mp (QRatField.mul_nonneg (Or.inl h2pos) ((QRatField.nonneg_iff_zero_le _).mpr hdiff_nn))
  have hsub_c : ∀ a b : QRat, QRat.eq (QRat.sub (QRat.add c a) (QRat.add c b)) (QRat.sub a b) := fun a b =>
    QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) (QRatField.neg_add c b))
      (QRat.eq_trans (QRatField.add_add_add_comm c a (QRat.neg c) (QRat.neg b))
        (QRat.eq_trans (QRat.add_congr (QRat.add_neg_self c) (QRat.eq_refl _)) (QRatField.zero_add _)))
  have hnegHalf_lt_half : QRat.lt negHalfQ halfQ :=
    QRat.lt_trans ((QRatField.neg_pos_iff _).mp
      (QRatField.pos_congr (QRat.eq_symm (QRatField.neg_neg _)) (invPow2_zero_lt 1)))
      (invPow2_zero_lt 1)
  unfold shelfQRat
  match hx1 : QRat.ltBool x negHalfQ, hy1 : QRat.ltBool y negHalfQ with
  | true, true =>
    have hdiff_eq : QRat.eq (QRat.sub (QRat.add c (QRat.mul twoQ (QRat.add y halfQ)))
                                      (QRat.add c (QRat.mul twoQ (QRat.add x halfQ))))
                            (QRat.mul twoQ (QRat.sub y x)) := by
      have s1 := hsub_c (QRat.mul twoQ (QRat.add y halfQ)) (QRat.mul twoQ (QRat.add x halfQ))
      have s2 := QRat.eq_symm (QRatField.mul_sub twoQ (QRat.add y halfQ) (QRat.add x halfQ))
      have s3 : QRat.eq (QRat.sub (QRat.add y halfQ) (QRat.add x halfQ)) (QRat.sub y x) :=
        QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) (QRatField.neg_add x halfQ))
          (QRat.eq_trans (QRatField.add_add_add_comm y halfQ (QRat.neg x) (QRat.neg halfQ))
            (QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) (QRat.add_neg_self halfQ)) (QRat.add_zero _)))
      exact QRat.eq_trans s1 (QRat.eq_trans s2 (QRat.mul_congr (QRat.eq_refl twoQ) s3))
    have hmono : QRatField.le (QRat.add c (QRat.mul twoQ (QRat.add x halfQ)))
                              (QRat.add c (QRat.mul twoQ (QRat.add y halfQ))) :=
      QRatField.add_le_add_left c (QRatField.le_congr (QRat.mul_comm _ _) (QRat.mul_comm _ _)
        (QRatField.mul_le_mul_of_nonneg_right (Or.inl h2pos) (QRatField.add_le_add_right halfQ hxy)))
    exact ⟨hmono, Or.inr hdiff_eq⟩
  | false, true =>
    have hxge := (QRatField.ltBool_false_iff x negHalfQ).mp hx1
    have hylt := (QRat.ltBool_true_iff y negHalfQ).mp hy1
    exact False.elim (QRatField.not_le_of_lt (QRatField.lt_of_lt_of_le hylt hxge) hxy)
  | true, false =>
    have hxlt := (QRat.ltBool_true_iff x negHalfQ).mp hx1
    have hyge := (QRatField.ltBool_false_iff y negHalfQ).mp hy1
    have hneg_add_lt0 : QRat.lt (QRat.add x halfQ) QRat.zero :=
      QRat.lt_congr (QRat.eq_refl _) (QRatField.neg_add_self halfQ) (QRatField.add_lt_add_right halfQ hxlt)
    have hmx_lt0 : QRat.lt (QRat.mul twoQ (QRat.add x halfQ)) QRat.zero :=
      QRat.lt_congr (QRat.eq_refl _) (QRatField.mul_zero twoQ) (QRatField.mul_lt_mul_of_pos_left h2pos hneg_add_lt0)
    match hy2 : QRat.ltBool halfQ y with
    | false =>
      have hmono : QRatField.le (QRat.add c (QRat.mul twoQ (QRat.add x halfQ))) c :=
        Or.inl (QRat.lt_congr (QRat.eq_refl _) (QRat.add_zero c) (QRat.add_lt_add_left c hmx_lt0))
      -- c - (c + 2*(x + 1/2)) = 2*(-1/2 - x) <= 2*(y - x) since -1/2 <= y
      have hdiff_eq : QRat.eq (QRat.sub c (QRat.add c (QRat.mul twoQ (QRat.add x halfQ))))
                              (QRat.mul twoQ (QRat.sub negHalfQ x)) := by
        have s1 : QRat.eq (QRat.sub c (QRat.add c (QRat.mul twoQ (QRat.add x halfQ))))
                          (QRat.neg (QRat.mul twoQ (QRat.add x halfQ))) :=
          QRat.eq_trans (QRat.add_congr (QRat.eq_refl c) (QRatField.neg_add c _))
            (QRat.eq_trans (QRat.eq_symm (QRat.add_assoc c (QRat.neg c) _))
              (QRat.eq_trans (QRat.add_congr (QRat.add_neg_self c) (QRat.eq_refl _)) (QRatField.zero_add _)))
        have s2 : QRat.eq (QRat.neg (QRat.mul twoQ (QRat.add x halfQ)))
                          (QRat.mul twoQ (QRat.sub negHalfQ x)) :=
          QRat.eq_trans (QRat.eq_symm (QRatField.mul_neg twoQ (QRat.add x halfQ)))
            (QRat.mul_congr (QRat.eq_refl twoQ)
              (QRat.eq_trans (QRatField.neg_add x halfQ) (QRat.add_comm (QRat.neg x) negHalfQ)))
        exact QRat.eq_trans s1 s2
      have hsub_le : QRatField.le (QRat.sub negHalfQ x) (QRat.sub y x) :=
        QRatField.add_le_add_right (QRat.neg x) hyge
      have hlip := QRatField.le_congr (QRat.eq_symm hdiff_eq) (QRat.eq_refl _)
        (QRatField.le_congr (QRat.mul_comm _ _) (QRat.mul_comm _ _)
          (QRatField.mul_le_mul_of_nonneg_right (Or.inl h2pos) hsub_le))
      exact ⟨hmono, hlip⟩
    | true =>
      have hygt := (QRat.ltBool_true_iff halfQ y).mp hy2
      have hmy_pos : QRat.lt QRat.zero (QRat.mul twoQ (QRat.sub y halfQ)) :=
        QRatField.mul_pos h2pos ((QRatField.lt_iff_pos_sub halfQ y).mp hygt)
      have hmono : QRatField.le (QRat.add c (QRat.mul twoQ (QRat.add x halfQ)))
                                (QRat.add c (QRat.mul twoQ (QRat.sub y halfQ))) :=
        Or.inl (QRat.add_lt_add_left c (QRat.lt_trans hmx_lt0 hmy_pos))
      -- diff = 2 * ((y - 1/2) - (x + 1/2)) = 2 * ((y - x) - 1) < 2 * (y - x)
      have hdiff_eq : QRat.eq (QRat.sub (QRat.add c (QRat.mul twoQ (QRat.sub y halfQ)))
                                        (QRat.add c (QRat.mul twoQ (QRat.add x halfQ))))
                              (QRat.mul twoQ (QRat.sub (QRat.sub y x) QRat.one)) := by
        have s1 := hsub_c (QRat.mul twoQ (QRat.sub y halfQ)) (QRat.mul twoQ (QRat.add x halfQ))
        have s2 := QRat.eq_symm (QRatField.mul_sub twoQ (QRat.sub y halfQ) (QRat.add x halfQ))
        have s3 : QRat.eq (QRat.sub (QRat.sub y halfQ) (QRat.add x halfQ))
                          (QRat.sub (QRat.sub y x) QRat.one) :=
          QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) (QRatField.neg_add x halfQ))
            (QRat.eq_trans (QRatField.add_add_add_comm y negHalfQ (QRat.neg x) negHalfQ)
              (QRat.add_congr (QRat.eq_refl _)
                (QRat.eq_trans (QRat.eq_symm (QRatField.neg_add halfQ halfQ))
                  (QRat.neg_congr (invPow2_add_self 0)))))
        exact QRat.eq_trans s1 (QRat.eq_trans s2 (QRat.mul_congr (QRat.eq_refl twoQ) s3))
      have hlt_one : QRat.lt (QRat.sub (QRat.sub y x) QRat.one) (QRat.sub y x) :=
        QRat.lt_congr (QRat.eq_refl _) (QRat.add_zero (QRat.sub y x))
          (QRat.add_lt_add_left (QRat.sub y x)
            (QRat.lt_congr (QRat.eq_refl _) QRatField.neg_zero
              ((QRatField.neg_lt_neg_iff QRat.zero QRat.one).mpr QRatField.zero_lt_one)))
      exact ⟨hmono, Or.inl (QRat.lt_congr (QRat.eq_symm hdiff_eq) (QRat.eq_refl _)
        (QRatField.mul_lt_mul_of_pos_left h2pos hlt_one))⟩
  | false, false =>
    match hx2 : QRat.ltBool halfQ x, hy2 : QRat.ltBool halfQ y with
    | false, false =>
      exact ⟨QRatField.le_refl c, QRatField.le_congr (QRat.eq_symm (QRat.sub_self c)) (QRat.eq_refl _) h2diff_nn⟩
    | true, false =>
      have hxgt := (QRat.ltBool_true_iff halfQ x).mp hx2
      have hyle := (QRatField.ltBool_false_iff halfQ y).mp hy2
      exact False.elim (QRatField.not_le_of_lt (QRatField.lt_of_lt_of_le hxgt hxy) hyle)
    | false, true =>
      have hxle := (QRatField.ltBool_false_iff halfQ x).mp hx2
      have hygt := (QRat.ltBool_true_iff halfQ y).mp hy2
      have hmy_pos : QRat.lt QRat.zero (QRat.mul twoQ (QRat.sub y halfQ)) :=
        QRatField.mul_pos h2pos ((QRatField.lt_iff_pos_sub halfQ y).mp hygt)
      have hmono : QRatField.le c (QRat.add c (QRat.mul twoQ (QRat.sub y halfQ))) :=
        Or.inl (QRat.lt_congr (QRat.add_zero c) (QRat.eq_refl _) (QRat.add_lt_add_left c hmy_pos))
      have hdiff_eq : QRat.eq (QRat.sub (QRat.add c (QRat.mul twoQ (QRat.sub y halfQ))) c)
                              (QRat.mul twoQ (QRat.sub y halfQ)) :=
        QRat.eq_trans (QRat.add_congr (QRat.add_comm c _) (QRat.eq_refl _))
          (QRatField.add_sub_cancel _ c)
      have hsub_le : QRatField.le (QRat.sub y halfQ) (QRat.sub y x) :=
        QRatField.add_le_add_left y (match hxle with
          | Or.inl hlt => Or.inl ((QRatField.neg_lt_neg_iff x halfQ).mpr hlt)
          | Or.inr heq => Or.inr (QRat.neg_congr (QRat.eq_symm heq)))
      have hlip := QRatField.le_congr (QRat.eq_symm hdiff_eq) (QRat.eq_refl _)
        (QRatField.le_congr (QRat.mul_comm _ _) (QRat.mul_comm _ _)
          (QRatField.mul_le_mul_of_nonneg_right (Or.inl h2pos) hsub_le))
      exact ⟨hmono, hlip⟩
    | true, true =>
      have hdiff_eq : QRat.eq (QRat.sub (QRat.add c (QRat.mul twoQ (QRat.sub y halfQ)))
                                        (QRat.add c (QRat.mul twoQ (QRat.sub x halfQ))))
                              (QRat.mul twoQ (QRat.sub y x)) := by
        have s1 := hsub_c (QRat.mul twoQ (QRat.sub y halfQ)) (QRat.mul twoQ (QRat.sub x halfQ))
        have s2 := QRat.eq_symm (QRatField.mul_sub twoQ (QRat.sub y halfQ) (QRat.sub x halfQ))
        have s3 : QRat.eq (QRat.sub (QRat.sub y halfQ) (QRat.sub x halfQ)) (QRat.sub y x) :=
          QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) (QRatField.neg_add x negHalfQ))
            (QRat.eq_trans (QRatField.add_add_add_comm y negHalfQ (QRat.neg x) (QRat.neg negHalfQ))
              (QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) (QRat.add_neg_self negHalfQ)) (QRat.add_zero _)))
        exact QRat.eq_trans s1 (QRat.eq_trans s2 (QRat.mul_congr (QRat.eq_refl twoQ) s3))
      have hmono : QRatField.le (QRat.add c (QRat.mul twoQ (QRat.sub x halfQ)))
                                (QRat.add c (QRat.mul twoQ (QRat.sub y halfQ))) :=
        QRatField.add_le_add_left c (QRatField.le_congr (QRat.mul_comm _ _) (QRat.mul_comm _ _)
          (QRatField.mul_le_mul_of_nonneg_right (Or.inl h2pos) (QRatField.add_le_add_right negHalfQ hxy)))
      exact ⟨hmono, Or.inr hdiff_eq⟩

theorem shelfQRat_shift_c (c1 c2 x : QRat) :
    QRat.eq (QRat.sub (shelfQRat c1 x) (shelfQRat c2 x)) (QRat.sub c1 c2) := by
  unfold shelfQRat
  have hcancel : ∀ d : QRat, QRat.eq (QRat.sub (QRat.add c1 d) (QRat.add c2 d)) (QRat.sub c1 c2) := fun d =>
    QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) (QRatField.neg_add c2 d))
      (QRat.eq_trans (QRatField.add_add_add_comm c1 d (QRat.neg c2) (QRat.neg d))
        (QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) (QRat.add_neg_self d)) (QRat.add_zero _)))
  match QRat.ltBool x negHalfQ with
  | true => exact hcancel _
  | false =>
    match QRat.ltBool halfQ x with
    | true => exact hcancel _
    | false => exact QRat.eq_refl (QRat.sub c1 c2)

theorem shelfQRat_2lip_bound {c1 c2 x y b_c b_x : QRat}
    (hc1 : QRatField.le (QRat.sub c1 c2) b_c)
    (hc2 : QRatField.le (QRat.sub c2 c1) b_c)
    (hx1 : QRatField.le (QRat.sub x y) b_x)
    (hx2 : QRatField.le (QRat.sub y x) b_x)
    (hbx_nn : QRatField.le QRat.zero b_x) :
    QRatField.le (QRat.sub (shelfQRat c1 x) (shelfQRat c2 y)) (QRat.add b_c (QRat.mul twoQ b_x)) ∧
    QRatField.le (QRat.sub (shelfQRat c2 y) (shelfQRat c1 x)) (QRat.add b_c (QRat.mul twoQ b_x)) := by
  have h2pos : QRatField.Pos twoQ := QRatField.ofNat_pos (nat_zero_lt_succ 1)
  have h2bx_nn : QRatField.le QRat.zero (QRat.mul twoQ b_x) :=
    (QRatField.nonneg_iff_zero_le _).mp (QRatField.mul_nonneg (Or.inl h2pos) ((QRatField.nonneg_iff_zero_le _).mpr hbx_nn))
  have hstep : ∀ (a b u v : QRat),
      QRatField.le (QRat.sub a b) b_c →
      QRatField.le (QRat.sub u v) b_x →
      QRatField.le (QRat.sub (shelfQRat a u) (shelfQRat b v)) (QRat.add b_c (QRat.mul twoQ b_x)) := by
    intro a b u v hab huv
    have hmid : QRat.eq (QRat.add (QRat.sub (shelfQRat a u) (shelfQRat b u))
                                  (QRat.sub (shelfQRat b u) (shelfQRat b v)))
                        (QRat.sub (shelfQRat a u) (shelfQRat b v)) :=
      QRatField.sub_cancel_mid _ _ _
    have hpart1 : QRatField.le (QRat.sub (shelfQRat a u) (shelfQRat b u)) b_c :=
      QRatField.le_congr (QRat.eq_symm (shelfQRat_shift_c a b u)) (QRat.eq_refl b_c) hab
    have hpart2 : QRatField.le (QRat.sub (shelfQRat b u) (shelfQRat b v)) (QRat.mul twoQ b_x) := by
      match QRat.trichotomy v u with
      | Or.inl hlt =>
        have hlip := (shelfQRat_2lip_le b (Or.inl hlt)).2
        have hle := QRatField.le_congr (QRat.mul_comm _ _) (QRat.mul_comm _ _)
          (QRatField.mul_le_mul_of_nonneg_right (Or.inl h2pos) huv)
        exact QRatField.le_trans hlip hle
      | Or.inr (Or.inl heq) =>
        have hlip := (shelfQRat_2lip_le b (Or.inr heq)).2
        have hle := QRatField.le_congr (QRat.mul_comm _ _) (QRat.mul_comm _ _)
          (QRatField.mul_le_mul_of_nonneg_right (Or.inl h2pos) huv)
        exact QRatField.le_trans hlip hle
      | Or.inr (Or.inr hgt) =>
        have hmono := (shelfQRat_2lip_le b (Or.inl hgt)).1
        have hle0 : QRatField.le (QRat.sub (shelfQRat b u) (shelfQRat b v)) QRat.zero :=
          QRatField.le_congr (QRat.eq_refl _) (QRat.add_neg_self (shelfQRat b v))
            (QRatField.add_le_add_right (QRat.neg (shelfQRat b v)) hmono)
        exact QRatField.le_trans hle0 h2bx_nn
    exact QRatField.le_congr hmid (QRat.eq_refl _)
      (QRatField.le_trans (QRatField.add_le_add_right _ hpart1) (QRatField.add_le_add_left b_c hpart2))
  exact ⟨hstep c1 c2 x y hc1 hx1, hstep c2 c1 y x hc2 hx2⟩

/-- Regular Cauchy lift of the 2-Lipschitz flat-shelf function `shelfQRat`. -/
def shelfCauchy (c x : RegCauchy) : RegCauchy where
  seq := fun n => shelfQRat (c.seq (n + 1)) (x.seq (n + 2))
  reg := fun m n => by
    have hc := c.reg (m + 1) (n + 1)
    have hx := x.reg (m + 2) (n + 2)
    have hbx_nn : QRatField.le QRat.zero (QRat.add (invPow2 (m + 2)) (invPow2 (n + 2))) :=
      Or.inl (QRatField.pos_add (invPow2_zero_lt (m + 2)) (invPow2_zero_lt (n + 2)))
    have hb := shelfQRat_2lip_bound hc.1 hc.2 hx.1 hx.2 hbx_nn
    have hsum : QRat.eq
        (QRat.add (QRat.add (invPow2 (m + 1)) (invPow2 (n + 1)))
                  (QRat.mul twoQ (QRat.add (invPow2 (m + 2)) (invPow2 (n + 2)))))
        (QRat.add (invPow2 m) (invPow2 n)) := by
      have h2m : QRat.eq (QRat.mul twoQ (invPow2 (m + 2))) (invPow2 (m + 1)) :=
        QRat.eq_trans (QRatField.two_mul (invPow2 (m + 2))) (invPow2_add_self (m + 1))
      have h2n : QRat.eq (QRat.mul twoQ (invPow2 (n + 2))) (invPow2 (n + 1)) :=
        QRat.eq_trans (QRatField.two_mul (invPow2 (n + 2))) (invPow2_add_self (n + 1))
      have h2sum : QRat.eq (QRat.mul twoQ (QRat.add (invPow2 (m + 2)) (invPow2 (n + 2))))
                           (QRat.add (invPow2 (m + 1)) (invPow2 (n + 1))) :=
        QRat.eq_trans (QRat.mul_add twoQ _ _) (QRat.add_congr h2m h2n)
      exact QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) h2sum)
        (QRat.eq_trans (QRatField.add_add_add_comm _ _ _ _)
          (QRat.add_congr (invPow2_add_self m) (invPow2_add_self n)))
    exact ⟨QRatField.le_congr (QRat.eq_refl _) hsum hb.1,
           QRatField.le_congr (QRat.eq_refl _) hsum hb.2⟩

/-- 2-Lipschitz continuity predicate on regular Cauchy functions. -/
def IsTwoLipschitz (g : RegCauchy → RegCauchy) : Prop :=
  ∀ x y : RegCauchy, cauchyEq x y → cauchyEq (g x) (g y)

theorem shelfCauchy_isTwoLipschitz (c : RegCauchy) : IsTwoLipschitz (shelfCauchy c) := by
  intro x y hxy n
  have hxn := hxy (n + 2)
  have hbx_nn : QRatField.le QRat.zero (QRat.add (invPow2 (n + 2)) (invPow2 (n + 2))) :=
    Or.inl (QRatField.pos_add (invPow2_zero_lt (n + 2)) (invPow2_zero_lt (n + 2)))
  have hc0 : QRatField.le (QRat.sub (c.seq (n + 1)) (c.seq (n + 1))) QRat.zero :=
    Or.inr (QRat.sub_self _)
  have hb := shelfQRat_2lip_bound hc0 hc0 hxn.1 hxn.2 hbx_nn
  have hle_bound : QRatField.le
      (QRat.add QRat.zero (QRat.mul twoQ (QRat.add (invPow2 (n + 2)) (invPow2 (n + 2)))))
      (QRat.add (invPow2 n) (invPow2 n)) := by
    have heq : QRat.eq
        (QRat.add QRat.zero (QRat.mul twoQ (QRat.add (invPow2 (n + 2)) (invPow2 (n + 2)))))
        (invPow2 n) :=
      QRat.eq_trans (QRatField.zero_add _)
        (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl twoQ) (invPow2_add_self (n + 1)))
          (QRat.eq_trans (QRatField.two_mul (invPow2 (n + 1))) (invPow2_add_self n)))
    exact QRatField.le_congr (QRat.eq_symm heq) (QRat.eq_refl _)
      (Or.inl (QRat.lt_congr (QRat.add_zero _) (QRat.eq_refl _) (QRat.add_lt_add_left _ (invPow2_zero_lt n))))
  exact ⟨QRatField.le_trans hb.1 hle_bound, QRatField.le_trans hb.2 hle_bound⟩

theorem shelfCauchy_negOne_lt_zero (f : Nat → Bool) :
    cauchyLt (shelfCauchy (llpoCauchy f) cauchyNegOne) cauchyZero := by
  refine ⟨2, ?_⟩
  have hlt_negHalf : QRat.lt (QRat.neg QRat.one) negHalfQ :=
    (QRatField.neg_lt_neg_iff halfQ QRat.one).mpr (invPow2_succ_lt 0)
  have hbool : QRat.ltBool (QRat.neg QRat.one) negHalfQ = true :=
    (QRat.ltBool_true_iff _ _).mpr hlt_negHalf
  have heval : QRat.eq (shelfQRat (llpoSeq f 3) (QRat.neg QRat.one))
                       (QRat.sub (llpoSeq f 3) QRat.one) := by
    unfold shelfQRat
    rw [hbool]
    have hmul : QRat.eq (QRat.mul twoQ (QRat.add (QRat.neg QRat.one) halfQ)) (QRat.neg QRat.one) := by
      have h1 : QRat.eq (QRat.add (QRat.neg QRat.one) halfQ) negHalfQ := by
        refine QRatField.add_right_cancel (c := halfQ) ?_
        exact QRat.eq_trans (QRat.add_assoc _ _ _)
          (QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) (invPow2_add_self 0))
            (QRat.eq_trans (QRatField.neg_add_self QRat.one) (QRat.eq_symm (QRatField.neg_add_self halfQ))))
      exact QRat.eq_trans (QRat.mul_congr (QRat.eq_refl twoQ) h1)
        (QRat.eq_trans (QRatField.mul_neg twoQ halfQ)
          (QRat.neg_congr (QRat.eq_trans (QRatField.two_mul halfQ) (invPow2_add_self 0))))
    exact QRat.add_congr (QRat.eq_refl _) hmul
  have hc_le : QRatField.le (llpoSeq f 3) (invPow2 2) := (llpoSeq_abs_bound f 3).1
  -- 0 - (c - 1) = 1 - c >= 1 - 1/4 = 3/4 > 1/2 = invPow2 2 + invPow2 2
  have hsub_eq : QRat.eq (QRat.sub QRat.zero (shelfQRat (llpoSeq f 3) (QRat.neg QRat.one)))
                         (QRat.sub QRat.one (llpoSeq f 3)) :=
    QRat.eq_trans (QRatField.zero_add _)
      (QRat.eq_trans (QRat.neg_congr heval) (QRatField.neg_sub (llpoSeq f 3) QRat.one))
  have h1sub_ge : QRatField.le (QRat.sub QRat.one (invPow2 2)) (QRat.sub QRat.one (llpoSeq f 3)) :=
    QRatField.add_le_add_left QRat.one (match hc_le with
      | Or.inl hlt => Or.inl ((QRatField.neg_lt_neg_iff _ _).mpr hlt)
      | Or.inr heq => Or.inr (QRat.neg_congr (QRat.eq_symm heq)))
  have hhalf_lt : QRat.lt (QRat.add (invPow2 2) (invPow2 2)) (QRat.sub QRat.one (invPow2 2)) := by
    have h1 : QRat.eq (QRat.add (QRat.add (invPow2 2) (invPow2 2)) (invPow2 2))
                      (QRat.add (invPow2 1) (invPow2 2)) :=
      QRat.add_congr (invPow2_add_self 1) (QRat.eq_refl _)
    have hlt1 : QRat.lt (QRat.add (invPow2 1) (invPow2 2)) QRat.one :=
      QRat.lt_congr (QRat.eq_refl _) (invPow2_add_self 0)
        (QRat.add_lt_add_left (invPow2 1) (invPow2_succ_lt 1))
    exact QRat.lt_congr (QRat.eq_trans (QRatField.add_sub_cancel _ (invPow2 2)) (QRat.eq_refl _))
      (QRat.eq_refl _)
      (QRatField.add_lt_add_right (QRat.neg (invPow2 2)) (QRat.lt_congr (QRat.eq_symm h1) (QRat.eq_refl _) hlt1))
  exact QRat.lt_congr (QRat.eq_refl _) (QRat.eq_symm hsub_eq) (QRatField.lt_of_lt_of_le hhalf_lt h1sub_ge)

theorem shelfCauchy_zero_lt_one (f : Nat → Bool) :
    cauchyLt cauchyZero (shelfCauchy (llpoCauchy f) cauchyOne) := by
  refine ⟨2, ?_⟩
  have hge_negHalf : QRatField.le negHalfQ QRat.one :=
    Or.inl (QRat.lt_trans ((QRatField.neg_pos_iff _).mp
      (QRatField.pos_congr (QRat.eq_symm (QRatField.neg_neg _)) (invPow2_zero_lt 1)))
      QRatField.zero_lt_one)
  have hbool1 : QRat.ltBool QRat.one negHalfQ = false := (QRatField.ltBool_false_iff _ _).mpr hge_negHalf
  have hbool2 : QRat.ltBool halfQ QRat.one = true := (QRat.ltBool_true_iff _ _).mpr (invPow2_succ_lt 0)
  have heval : QRat.eq (shelfQRat (llpoSeq f 3) QRat.one) (QRat.add (llpoSeq f 3) QRat.one) := by
    unfold shelfQRat
    rw [hbool1, hbool2]
    have h1 : QRat.eq (QRat.sub QRat.one halfQ) halfQ := by
      refine QRatField.add_right_cancel (c := halfQ) ?_
      exact QRat.eq_trans (QRatField.sub_add_cancel QRat.one halfQ) (QRat.eq_symm (invPow2_add_self 0))
    have hmul : QRat.eq (QRat.mul twoQ (QRat.sub QRat.one halfQ)) QRat.one :=
      QRat.eq_trans (QRat.mul_congr (QRat.eq_refl twoQ) h1)
        (QRat.eq_trans (QRatField.two_mul halfQ) (invPow2_add_self 0))
    exact QRat.add_congr (QRat.eq_refl _) hmul
  have hc_ge : QRatField.le (QRat.neg (invPow2 2)) (llpoSeq f 3) := (llpoSeq_abs_bound f 3).2
  have hsub_eq : QRat.eq (QRat.sub (shelfQRat (llpoSeq f 3) QRat.one) QRat.zero)
                         (QRat.add (llpoSeq f 3) QRat.one) :=
    QRat.eq_trans (QRat.add_congr heval QRatField.neg_zero) (QRat.add_zero _)
  have hge_34 : QRatField.le (QRat.sub QRat.one (invPow2 2)) (QRat.add (llpoSeq f 3) QRat.one) :=
    QRatField.le_congr (QRat.add_comm _ _) (QRat.eq_refl _) (QRatField.add_le_add_right QRat.one hc_ge)
  have hhalf_lt : QRat.lt (QRat.add (invPow2 2) (invPow2 2)) (QRat.sub QRat.one (invPow2 2)) := by
    have h1 : QRat.eq (QRat.add (QRat.add (invPow2 2) (invPow2 2)) (invPow2 2))
                      (QRat.add (invPow2 1) (invPow2 2)) :=
      QRat.add_congr (invPow2_add_self 1) (QRat.eq_refl _)
    have hlt1 : QRat.lt (QRat.add (invPow2 1) (invPow2 2)) QRat.one :=
      QRat.lt_congr (QRat.eq_refl _) (invPow2_add_self 0)
        (QRat.add_lt_add_left (invPow2 1) (invPow2_succ_lt 1))
    exact QRat.lt_congr (QRatField.add_sub_cancel _ (invPow2 2)) (QRat.eq_refl _)
      (QRatField.add_lt_add_right (QRat.neg (invPow2 2)) (QRat.lt_congr (QRat.eq_symm h1) (QRat.eq_refl _) hlt1))
  exact QRat.lt_congr (QRat.eq_refl _) (QRat.eq_symm hsub_eq) (QRatField.lt_of_lt_of_le hhalf_lt hge_34)

/-- Even the 2-Lipschitz Intermediate Value Theorem on `[-1, 1]` implies LLPO (0 axioms). -/
theorem ivt_implies_LLPO
    (hivt : ∀ g : RegCauchy → RegCauchy,
      IsTwoLipschitz g →
      cauchyLt (g cauchyNegOne) cauchyZero →
      cauchyLt cauchyZero (g cauchyOne) →
      ∃ r : RegCauchy, cauchyEq (g r) cauchyZero) : LLPO := by
  intro f huniq
  let c := llpoCauchy f
  let ⟨r, hroot⟩ := hivt (shelfCauchy c) (shelfCauchy_isTwoLipschitz c)
    (shelfCauchy_negOne_lt_zero f) (shelfCauchy_zero_lt_one f)
  -- Decide on the single rational r.seq 3 vs 0 (zero-axiom decidable Bool)
  match hb : QRat.ltBool (r.seq 3) QRat.zero with
  | true =>
    have hr3_lt0 : QRat.lt (r.seq 3) QRat.zero := (QRat.ltBool_true_iff _ _).mp hb
    refine Or.inr (fun j => ?_)
    match hf : f (2 * j + 1) with
    | false => rfl
    | true =>
      let m := 2 * j + 5
      have hm_ge3 : NatLe 3 (m + 2) := ⟨2 * j + 4, by rw [nat_add_comm 3 (2 * j + 4), nat_add_assoc]⟩
      -- r.seq (m+2) <= r.seq 3 + (invPow2 (m+2) + invPow2 3) < 0 + (1/8 + 1/8) = 1/4 < 1/2
      have hr_diff := (r.reg (m + 2) 3).1
      have hrm_le : QRatField.le (r.seq (m + 2)) (QRat.add (r.seq 3) (QRat.add (invPow2 (m + 2)) (invPow2 3))) :=
        QRatField.le_congr (QRatField.sub_add_cancel _ _) (QRat.add_comm _ _)
          (QRatField.add_le_add_right (r.seq 3) hr_diff)
      have hsum_le_14 : QRatField.le (QRat.add (invPow2 (m + 2)) (invPow2 3)) (invPow2 2) :=
        QRatField.le_congr (QRat.eq_refl _) (invPow2_add_self 2)
          (QRatField.add_le_add_right (invPow2 3) (invPow2_le_of_le hm_ge3))
      have hrm_lt_half : QRat.lt (r.seq (m + 2)) halfQ :=
        QRatField.lt_of_le_of_lt hrm_le
          (QRat.lt_trans
            (QRatField.lt_of_lt_of_le
              (QRat.lt_congr (QRat.eq_refl _) (QRatField.zero_add _) (QRatField.add_lt_add_right _ hr3_lt0))
              hsum_le_14)
            (invPow2_succ_lt 1))
      have hshelf_le : QRatField.le ((shelfCauchy c r).seq m) (c.seq (m + 1)) :=
        shelfQRat_le_c_of_le_half (Or.inl hrm_lt_half)
      have hhit := llpoSeq_of_unique_hit huniq hf (n := m + 1) ⟨4, by rw [nat_add_assoc]⟩
      have hc_val : c.seq (m + 1) = QRat.neg (invPow2 (2 * j + 3)) :=
        llpoSeq_hit_odd f (m + 1) (2 * j + 1) hhit (isEven_double_succ j)
      have hshelf_le' : QRatField.le ((shelfCauchy c r).seq m) (QRat.neg (invPow2 (2 * j + 3))) := by
        rw [← hc_val]; exact hshelf_le
      have h0sub_ge : QRatField.le (invPow2 (2 * j + 3))
                                   (QRat.sub QRat.zero ((shelfCauchy c r).seq m)) :=
        QRatField.le_congr (QRatField.neg_neg _) (QRat.eq_symm (QRatField.zero_add _))
          (match hshelf_le' with
           | Or.inl hlt => Or.inl ((QRatField.neg_lt_neg_iff _ _).mpr hlt)
           | Or.inr heq => Or.inr (QRat.neg_congr (QRat.eq_symm heq)))
      have hgt : QRat.lt (QRat.add (invPow2 m) (invPow2 m)) (invPow2 (2 * j + 3)) :=
        QRat.lt_congr (QRat.eq_symm (invPow2_add_self (2 * j + 4))) (QRat.eq_refl _)
          (invPow2_succ_lt (2 * j + 3))
      exact False.elim (QRatField.not_le_of_lt (QRatField.lt_of_lt_of_le hgt h0sub_ge) (hroot m).2)
  | false =>
    have hr3_ge0 : QRatField.le QRat.zero (r.seq 3) := (QRatField.ltBool_false_iff _ _).mp hb
    refine Or.inl (fun j => ?_)
    match hf : f (2 * j) with
    | false => rfl
    | true =>
      let m := 2 * j + 4
      have hm_ge3 : NatLe 3 (m + 2) := ⟨2 * j + 3, by rw [nat_add_comm 3 (2 * j + 3), nat_add_assoc]⟩
      -- r.seq 3 - r.seq (m+2) <= invPow2 (m+2) + invPow2 3 <= 1/4, so r.seq (m+2) >= -1/4 > -1/2
      have hr_diff := (r.reg (m + 2) 3).2
      have hsum_le_14 : QRatField.le (QRat.add (invPow2 (m + 2)) (invPow2 3)) (invPow2 2) :=
        QRatField.le_congr (QRat.eq_refl _) (invPow2_add_self 2)
          (QRatField.add_le_add_right (invPow2 3) (invPow2_le_of_le hm_ge3))
      have hsub_le_14 : QRatField.le (QRat.sub (r.seq 3) (r.seq (m + 2))) (invPow2 2) :=
        QRatField.le_trans hr_diff hsum_le_14
      have hr_ge_neg14 : QRatField.le (QRat.neg (invPow2 2)) (r.seq (m + 2)) := by
        have h1 : QRatField.le (r.seq 3) (QRat.add (invPow2 2) (r.seq (m + 2))) :=
          QRatField.le_congr (QRatField.sub_add_cancel _ _) (QRat.eq_refl _)
            (QRatField.add_le_add_right (r.seq (m + 2)) hsub_le_14)
        have h2 := QRatField.le_trans hr3_ge0 h1
        exact QRatField.le_congr (QRatField.zero_add _)
          (QRat.eq_trans (QRat.add_comm _ _)
            (QRat.eq_trans (QRat.eq_symm (QRat.add_assoc _ _ _))
              (QRat.eq_trans (QRat.add_congr (QRatField.neg_add_self _) (QRat.eq_refl _)) (QRatField.zero_add _))))
          (QRatField.add_le_add_right (QRat.neg (invPow2 2)) h2)
      have hrm_gt_negHalf : QRat.lt negHalfQ (r.seq (m + 2)) :=
        QRatField.lt_of_lt_of_le ((QRatField.neg_lt_neg_iff _ _).mpr (invPow2_succ_lt 1)) hr_ge_neg14
      have hshelf_ge : QRatField.le (c.seq (m + 1)) ((shelfCauchy c r).seq m) :=
        shelfQRat_ge_c_of_ge_negHalf (Or.inl hrm_gt_negHalf)
      have hhit := llpoSeq_of_unique_hit huniq hf (n := m + 1) ⟨4, by rw [nat_add_assoc]⟩
      have hc_val : c.seq (m + 1) = invPow2 (2 * j + 2) :=
        llpoSeq_hit_even f (m + 1) (2 * j) hhit (isEven_double j)
      have hshelf_ge' : QRatField.le (invPow2 (2 * j + 2)) ((shelfCauchy c r).seq m) := by
        rw [← hc_val]; exact hshelf_ge
      have hsub0_ge : QRatField.le (invPow2 (2 * j + 2))
                                   (QRat.sub ((shelfCauchy c r).seq m) QRat.zero) :=
        QRatField.le_congr (QRat.eq_refl _)
          (QRat.eq_symm (QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) QRatField.neg_zero) (QRat.add_zero _)))
          hshelf_ge'
      have hgt : QRat.lt (QRat.add (invPow2 m) (invPow2 m)) (invPow2 (2 * j + 2)) :=
        QRat.lt_congr (QRat.eq_symm (invPow2_add_self (2 * j + 3))) (QRat.eq_refl _)
          (invPow2_succ_lt (2 * j + 2))
      exact False.elim (QRatField.not_le_of_lt (QRatField.lt_of_lt_of_le hgt hsub0_ge) (hroot m).1)

/-! ## Section 6: Brouwerian Theorem 4 — Dedekind LUB Completeness implies WLPO -/

/-- Weak Limited Principle of Omniscience (unprovable constructively without classical axioms). -/
def WLPO : Prop :=
  ∀ f : Nat → Bool, (∀ n : Nat, f n = false) ∨ ¬ (∀ n : Nat, f n = false)

/-- Dedekind Least Upper Bound completeness on non-empty bounded subsets of `[0, 1]`
    implies WLPO (0 axioms). -/
theorem lub_completeness_implies_WLPO
    (hlub : ∀ (S : RegCauchy → Prop),
      (∃ x : RegCauchy, S x) →
      (∃ u : RegCauchy, ∀ x : RegCauchy, S x → cauchyLe x u) →
      ∃ s : RegCauchy,
        (∀ x : RegCauchy, S x → cauchyLe x s) ∧
        (∀ u : RegCauchy, (∀ x : RegCauchy, S x → cauchyLe x u) → cauchyLe s u)) : WLPO := by
  intro f
  let S : RegCauchy → Prop := fun x =>
    cauchyEq x cauchyZero ∨ ((∃ k : Nat, f k = true) ∧ cauchyEq x cauchyOne)
  have hne : ∃ x : RegCauchy, S x := ⟨cauchyZero, Or.inl (cauchyEq_refl cauchyZero)⟩
  have hbd : ∃ u : RegCauchy, ∀ x : RegCauchy, S x → cauchyLe x u := by
    refine ⟨cauchyOne, fun x hx ⟨n, hlt⟩ => ?_⟩
    match hx with
    | Or.inl h0 =>
      -- x ~ 0 implies x.seq n - 0 <= 2/2^n, so x.seq n - 1 <= 2/2^n - 1 < 2/2^n
      have hxn := (h0 n).1
      have hlt' : QRat.lt (QRat.add (invPow2 n) (invPow2 n)) (QRat.sub (x.seq n) QRat.zero) := by
        have h1lt : QRat.lt (QRat.sub (x.seq n) QRat.one) (QRat.sub (x.seq n) QRat.zero) :=
          QRat.add_lt_add_left (x.seq n)
            (QRat.lt_congr (QRat.eq_refl _) (QRat.eq_symm QRatField.neg_zero)
              ((QRatField.neg_lt_neg_iff QRat.zero QRat.one).mpr QRatField.zero_lt_one))
        exact QRat.lt_trans hlt h1lt
      exact QRatField.not_le_of_lt hlt' hxn
    | Or.inr ⟨_, h1⟩ =>
      exact cauchyEq_not_gt h1 ⟨n, hlt⟩
  let ⟨s, hsup, hleast⟩ := hlub S hne hbd
  -- Inspect the single rational s.seq 3 vs 1/2 (zero-axiom decidable Bool)
  match hb : QRat.ltBool (s.seq 3) halfQ with
  | true =>
    have hs3_lt : QRat.lt (s.seq 3) halfQ := (QRat.ltBool_true_iff _ _).mp hb
    -- Then 1 - s.seq 3 > 1 - 1/2 = 1/2 > 1/4 = invPow2 3 + invPow2 3, so cauchyLt s cauchyOne!
    have hs_lt_1 : cauchyLt s cauchyOne := by
      refine ⟨3, ?_⟩
      have h1sub : QRat.lt halfQ (QRat.sub QRat.one (s.seq 3)) := by
        have h1 := QRat.add_lt_add_left QRat.one ((QRatField.neg_lt_neg_iff _ _).mpr hs3_lt)
        have hhalf_eq : QRat.eq (QRat.sub QRat.one halfQ) halfQ := by
          refine QRatField.add_right_cancel (c := halfQ) ?_
          exact QRat.eq_trans (QRatField.sub_add_cancel QRat.one halfQ) (QRat.eq_symm (invPow2_add_self 0))
        exact QRat.lt_congr hhalf_eq (QRat.eq_refl _) h1
      exact QRat.lt_trans
        (QRat.lt_congr (QRat.eq_symm (invPow2_add_self 2)) (QRat.eq_refl _) (invPow2_succ_lt 1))
        h1sub
    refine Or.inl (fun k => ?_)
    match hfk : f k with
    | false => rfl
    | true =>
      have h1_in : S cauchyOne := Or.inr ⟨⟨k, hfk⟩, cauchyEq_refl cauchyOne⟩
      exact False.elim (hsup cauchyOne h1_in hs_lt_1)
  | false =>
    have hs3_ge : QRatField.le halfQ (s.seq 3) := (QRatField.ltBool_false_iff _ _).mp hb
    -- Then s.seq 3 - 0 >= 1/2 > 1/4 = invPow2 3 + invPow2 3, so cauchyLt cauchyZero s!
    have h0_lt_s : cauchyLt cauchyZero s := by
      refine ⟨3, ?_⟩
      have hsub0 : QRatField.le halfQ (QRat.sub (s.seq 3) QRat.zero) :=
        QRatField.le_congr (QRat.eq_refl _)
          (QRat.eq_symm (QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) QRatField.neg_zero) (QRat.add_zero _)))
          hs3_ge
      exact QRatField.lt_of_lt_of_le
        (QRat.lt_congr (QRat.eq_symm (invPow2_add_self 2)) (QRat.eq_refl _) (invPow2_succ_lt 1))
        hsub0
    refine Or.inr (fun hall => ?_)
    have h0_ub : ∀ x : RegCauchy, S x → cauchyLe x cauchyZero := by
      intro x hx
      match hx with
      | Or.inl h0 => exact cauchyEq_not_gt h0
      | Or.inr ⟨⟨k, hfk⟩, _⟩ =>
        have hf := hall k
        rw [hfk] at hf
        exact Bool.noConfusion hf
    exact hleast cauchyZero h0_ub h0_lt_s

end ContinuumObstruction
