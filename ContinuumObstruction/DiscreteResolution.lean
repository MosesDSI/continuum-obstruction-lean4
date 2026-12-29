import ContinuumObstruction.QExt
import ContinuumObstruction.BrouwerianObstructions

/-!
  ContinuumObstruction.DiscreteResolution —
  Zero-axiom, zero-Quot, zero-NatOps discrete resolutions standing directly alongside
  the Brouwerian obstructions in `BrouwerianObstructions.lean`:

  1. Exact rational measurement residue floor (`rational_measurement_gap`):
     For any `NoRatSqrt d` and any rational measurement `r = a / b` with `0 < r <= d`,
     `|sqrt(d) - r| > 1 / (2 * d * b^2)` (exact resolution-governed gap, never closes to 0).
  2. Exact discrete polynomial cut resolution (`qrat_cut_open`, `qext_cut_resolved`,
     `qext_second_cut_still_open`): resolves `x^2 - d = 0` without R or LLPO, while
     independent cuts stay open at every finite layer.
  3. Exact norm-1 opposed contraction without equilibrium (`pell_conj_pow_norm_one`,
     `pell_pow_mul_conj_pow`, `pell_conj_pow_pos`, `pell_conj_pow_strictly_decreasing`,
     `pell_conj_pow_lt_invPow2`), instantiated on the Wave-Trap units:
       - d = 30  : (11, 2)   since 11^2 = 30 * 2^2 + 1
       - d = 33  : (23, 4)   since 23^2 = 33 * 4^2 + 1
       - d = 110 : (21, 2)   since 21^2 = 110 * 2^2 + 1
       - d = 2   : (3, 2)    since 3^2  = 2 * 2^2 + 1
  4. Side-by-side master contrast theorem (`continuum_obstruction_vs_discrete_resolution`).

  Zero Mathlib, zero axioms, zero Nat sub/div/mod, zero macros.
-/

namespace ContinuumObstruction

/-! ## Section 1: Exact rational measurement residue floor (Liouville quadratic bound) -/

theorem qrat_pos_as_nat_div (r : QRat) (hr : QRat.pos r) :
    ∃ a : Nat, NatLt 0 a ∧ QRat.eq (QRat.mul (QRat.ofNat r.den) r) (QRat.ofNat a) := by
  have hlt : NatLt r.num.m r.num.p := hr
  match hlt with
  | ⟨k, hk⟩ =>
    refine ⟨k + 1, nat_zero_lt_succ k, ?_⟩
    have hnum : DZ.eq r.num (DZ.ofNat (k + 1)) := by
      show r.num.p + 0 = (k + 1) + r.num.m
      rw [nat_add_zero, nat_add_comm]
      exact hk.symm
    -- (r.den / 1) * (r.num / r.den) = (r.den * r.num) / r.den ~ r.num / 1 ~ (k+1) / 1
    show DZ.eq (DZ.mul (DZ.mul (DZ.ofNat r.den) r.num) DZ.one)
               (DZ.mul (DZ.ofNat (k + 1)) (QRat.mul (QRat.ofNat r.den) r).denZ)
    have hden : DZ.eq (QRat.mul (QRat.ofNat r.den) r).denZ (DZ.ofNat r.den) :=
      DZ.eq_trans (QRat.mul_denZ (QRat.ofNat r.den) r)
        (DZ.eq_trans (DZ.mul_comm DZ.one r.denZ) (DZ.mul_one r.denZ))
    exact DZ.eq_trans (DZ.mul_one _)
      (DZ.eq_trans (DZ.mul_congr_right (DZ.ofNat r.den) hnum)
        (DZ.eq_trans (DZ.mul_comm (DZ.ofNat r.den) (DZ.ofNat (k + 1)))
          (DZ.mul_congr_right (DZ.ofNat (k + 1)) (DZ.eq_symm hden))))

theorem ext_diff_sq (F : OrderedSetoidField) (x y : F.K) :
    F.eq (F.sub (F.mul x x) (F.mul y y)) (F.mul (F.sub x y) (F.add x y)) := by
  have s1 := F.sub_mul x y (F.add x y)
  have s2 := F.sub_congr (F.mul_add x x y) (F.mul_add y x y)
  have hclean : F.eq (F.sub (F.add (F.mul x x) (F.mul x y)) (F.add (F.mul y x) (F.mul y y)))
                     (F.sub (F.mul x x) (F.mul y y)) := by
    have h1 : F.eq (F.sub (F.add (F.mul x x) (F.mul x y)) (F.add (F.mul y x) (F.mul y y)))
                   (F.add (F.sub (F.mul x x) (F.mul y y)) (F.add (F.mul x y) (F.neg (F.mul y x)))) :=
      F.eq_trans (F.add_congr (F.eq_refl _) (F.neg_add (F.mul y x) (F.mul y y)))
        (F.eq_trans (F.add_congr (F.eq_refl _) (F.add_comm (F.neg (F.mul y x)) (F.neg (F.mul y y))))
          (F.add_add_add_comm (F.mul x x) (F.mul x y) (F.neg (F.mul y y)) (F.neg (F.mul y x))))
    have h2 : F.eq (F.add (F.mul x y) (F.neg (F.mul y x))) F.zero :=
      F.eq_trans (F.add_congr (F.mul_comm x y) (F.eq_refl _)) (F.add_neg_self (F.mul y x))
    exact F.eq_trans h1 (F.eq_trans (F.add_congr (F.eq_refl _) h2) (F.add_zero _))
  exact F.eq_symm (F.eq_trans s1 (F.eq_trans s2 hclean))

theorem nat_lt_sq_of_gt_one {d : Nat} (hd1 : NatLt 1 d) : NatLt d (d * d) := by
  match hd1 with
  | ⟨k, hk⟩ =>
    have hdeq : d = k + 2 := by rw [← hk, nat_succ_add, nat_zero_add, nat_add_comm]
    refine ⟨d * k + (k + 1), ?_⟩
    have hmul : d * d = d + (d * k + d) := by
      have s1 : d * (k + 2) = d * k + (d + d) := by
        rw [nat_mul_add, nat_mul_succ, nat_mul_one]
      have s2 : d * d = d * k + (d + d) := by
        conv => lhs; rhs; rw [hdeq]
        exact s1
      rw [s2, ← nat_add_assoc (d * k) d d, nat_add_comm (d * k + d) d]
    rw [hmul, nat_add_assoc (d * k) (k + 1) 1, ← hdeq]

/-- Exact quadratic measurement gap: for any `NoRatSqrt d` and any rational readout
    `r = a / b` with `0 < r <= d`, the distance between `sqrt(d)` and `r` strictly exceeds
    `1 / (2 * d * b^2)`. Zero NatOps, zero axioms. -/
theorem rational_measurement_gap {d : Nat} (hd : NoRatSqrt d) (r : QRat)
    (hr_pos : QRat.pos r) (hr_le : QRatField.le r (QRat.ofNat d)) :
    let K := QExt QRatField d (noRatSqrt_qrat hd)
    let s := ExtPair.gen QRatField
    let floorQ := QRat.inv (QRat.ofNat (2 * d * (r.den * r.den)))
    K.lt (K.ofQRat floorQ) (K.sub s (K.ofQRat r)) ∨
    K.lt (K.ofQRat floorQ) (K.sub (K.ofQRat r) s) := by
  let hnd := noRatSqrt_qrat hd
  let K := QExt QRatField d hnd
  let s := ExtPair.gen QRatField
  let b := r.den
  let floorQ := QRat.inv (QRat.ofNat (2 * d * (b * b)))
  have hd1 : NatLt 1 d := QRatField.noFieldSqrt_gt_one hnd
  have hd0 : NatLt 0 d := QRatField.noFieldSqrt_pos hnd
  have hb0 : NatLt 0 b := QRat.den_pos r
  have hb2_pos : NatLt 0 (b * b) := nat_mul_pos hb0 hb0
  have h2d_pos : NatLt 0 (2 * d) := nat_mul_pos (nat_zero_lt_succ 1) hd0
  have h2db2_pos : NatLt 0 (2 * d * (b * b)) := nat_mul_pos h2d_pos hb2_pos
  have hs_pos : K.Pos s := by
    have hsub : ExtPair.eq QRatField (ExtPair.sub QRatField s (ExtPair.zero QRatField)) s :=
      ⟨QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) QRatField.neg_zero) (QRat.add_zero _),
       QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) QRatField.neg_zero) (QRat.add_zero _)⟩
    exact ExtPair.pos_congr QRatField d (ExtPair.eq_symm QRatField hsub)
      (Or.inl ⟨Or.inr (QRat.eq_refl QRat.zero), Or.inl QRatField.zero_lt_one, Or.inr QRatField.zero_lt_one⟩)
  have hs_sq : K.eq (K.mul s s) (K.ofNat d) := ExtPair.gen_mul_gen QRatField d
  -- s < d since s^2 = d < d * d and d > 1
  have hs_lt_d : K.lt s (K.ofNat d) := by
    have hsq_lt : K.lt (K.mul s s) (K.mul (K.ofNat d) (K.ofNat d)) :=
      K.lt_congr (K.eq_symm hs_sq) (K.ofNat_mul d d) (K.ofNat_lt (nat_lt_sq_of_gt_one hd1))
    exact K.lt_of_sq_lt_sq (Or.inl (K.ofNat_pos hd0)) hsq_lt
  -- s + r < 2 * d
  have hsr_lt_2d : K.lt (K.add s (K.ofQRat r)) (K.ofNat (2 * d)) := by
    have hr_le_d : K.le (K.ofQRat r) (K.ofNat d) :=
      match hr_le with
      | Or.inl hlt => Or.inl ((K.ofQRat_lt r (QRat.ofNat d)).mp hlt)
      | Or.inr heq => Or.inr (K.ofQRat_congr heq)
    have h1 := K.lt_of_lt_of_le (K.add_lt_add_right (K.ofQRat r) hs_lt_d) (K.add_le_add_left (K.ofNat d) hr_le_d)
    have h2d_eq : K.eq (K.add (K.ofNat d) (K.ofNat d)) (K.ofNat (2 * d)) :=
      K.eq_trans (K.eq_symm (K.two_mul (K.ofNat d))) (K.eq_symm (K.ofNat_mul 2 d))
    exact K.lt_congr (K.eq_refl _) h2d_eq h1
  -- Express r as a / b with a > 0
  let ⟨a, _, hab⟩ := qrat_pos_as_nat_div r hr_pos
  have hbr2 : QRat.eq (QRat.mul (QRat.ofNat (b * b)) (QRat.mul r r)) (QRat.ofNat (a * a)) :=
    QRat.eq_trans (QRat.mul_congr (QRat.ofNat_mul b b) (QRat.eq_refl _))
      (QRat.eq_trans (QRatField.mul_mul_mul_comm (QRat.ofNat b) (QRat.ofNat b) r r)
        (QRat.eq_trans (QRat.mul_congr hab hab) (QRat.eq_symm (QRat.ofNat_mul a a))))
  have hfloor_pos : K.Pos (K.ofQRat floorQ) :=
    (K.ofQRat_pos_iff floorQ).mpr ((QRat.pos_iff_zero_lt _).mpr (QRatField.inv_pos (QRatField.ofNat_pos h2db2_pos)))
  have h2db2_mul_floor : K.eq (K.mul (K.ofNat (2 * d * (b * b))) (K.ofQRat floorQ)) K.one :=
    K.eq_trans (K.eq_symm (K.ofQRat_mul (QRat.ofNat (2 * d * (b * b))) floorQ))
      (K.eq_trans (K.ofQRat_congr (QRat.mul_inv_cancel (QRatField.pos_not_zero (QRatField.ofNat_pos h2db2_pos))))
        K.ofQRat_one)
  have h2d_k_pos : K.Pos (K.ofNat (2 * d)) := K.ofNat_pos h2d_pos
  have hb2_k_pos : K.Pos (K.ofNat (b * b)) := K.ofNat_pos hb2_pos
  have h2db2_k_pos : K.Pos (K.ofNat (2 * d * (b * b))) := K.ofNat_pos h2db2_pos
  match nat_trichotomy (a * a) (d * (b * b)) with
  | Or.inr (Or.inl heq) => exact False.elim (hd a b hb0 heq)
  | Or.inl ⟨k, hk⟩ =>
    -- a*a + (k+1) = d*(b*b) => 1 <= d*(b*b) - a*a = b^2 * (d - r^2) = b^2 * (s - r) * (s + r) < b^2 * (s - r) * (2*d)
    left
    have hdiff_ge1 : QRatField.le QRat.one (QRat.mul (QRat.ofNat (b * b)) (QRat.sub (QRat.ofNat d) (QRat.mul r r))) := by
      have h1 : QRat.eq (QRat.mul (QRat.ofNat (b * b)) (QRat.sub (QRat.ofNat d) (QRat.mul r r)))
                        (QRat.ofNat (k + 1)) := by
        have t1 := QRatField.mul_sub (QRat.ofNat (b * b)) (QRat.ofNat d) (QRat.mul r r)
        have t2 : QRat.eq (QRat.mul (QRat.ofNat (b * b)) (QRat.ofNat d)) (QRat.ofNat (d * (b * b))) :=
          QRat.eq_trans (QRat.mul_comm _ _) (QRat.eq_symm (QRat.ofNat_mul d (b * b)))
        have t3 : QRat.eq (QRat.sub (QRat.ofNat (d * (b * b))) (QRat.ofNat (a * a))) (QRat.ofNat (k + 1)) := by
          rw [← hk]
          exact QRat.eq_trans (QRat.sub_congr (QRat.ofNat_add (a * a) (k + 1)) (QRat.eq_refl _))
            (QRat.eq_trans (QRat.add_congr (QRat.add_comm _ _) (QRat.eq_refl _))
              (QRatField.add_sub_cancel (QRat.ofNat (k + 1)) (QRat.ofNat (a * a))))
        exact QRat.eq_trans t1 (QRat.eq_trans (QRat.sub_congr t2 hbr2) t3)
      have h1le : QRatField.le QRat.one (QRat.ofNat (k + 1)) :=
        match k with
        | 0 => QRatField.le_refl QRat.one
        | j + 1 => Or.inl ((QRat.ofNat_lt_iff 1 (j + 2)).mpr ⟨j, by rw [nat_succ_add, nat_zero_add, nat_add_comm]⟩)
      exact QRatField.le_congr (QRat.eq_refl QRat.one) (QRat.eq_symm h1) h1le
    have hdiff_k_ge1 : K.le K.one (K.mul (K.ofNat (b * b)) (K.sub (K.ofNat d) (K.mul (K.ofQRat r) (K.ofQRat r)))) := by
      have htransfer : K.le (K.ofQRat QRat.one)
                            (K.ofQRat (QRat.mul (QRat.ofNat (b * b)) (QRat.sub (QRat.ofNat d) (QRat.mul r r)))) :=
        match hdiff_ge1 with
        | Or.inl hlt => Or.inl ((K.ofQRat_lt _ _).mp hlt)
        | Or.inr heq => Or.inr (K.ofQRat_congr heq)
      have hR : K.eq (K.ofQRat (QRat.mul (QRat.ofNat (b * b)) (QRat.sub (QRat.ofNat d) (QRat.mul r r))))
                     (K.mul (K.ofNat (b * b)) (K.sub (K.ofNat d) (K.mul (K.ofQRat r) (K.ofQRat r)))) :=
        K.eq_trans (K.ofQRat_mul _ _)
          (K.mul_congr (K.eq_refl _)
            (K.eq_trans (K.ofQRat_sub _ _) (K.sub_congr (K.eq_refl _) (K.ofQRat_mul r r))))
      exact K.le_congr K.ofQRat_one hR htransfer
    have hs_sub_r_pos : K.Pos (K.sub s (K.ofQRat r)) := by
      have hsq_pos : K.Pos (K.sub (K.ofNat d) (K.mul (K.ofQRat r) (K.ofQRat r))) := by
        have hpos_prod := K.lt_of_lt_of_le K.zero_lt_one hdiff_k_ge1
        match K.pos_trichotomy (K.sub (K.ofNat d) (K.mul (K.ofQRat r) (K.ofQRat r))) with
        | Or.inl hp => exact hp
        | Or.inr (Or.inl h0) =>
          exact False.elim (K.pos_not_zero hpos_prod (K.eq_trans (K.mul_congr (K.eq_refl _) h0) (K.mul_zero _)))
        | Or.inr (Or.inr hn) =>
          have hneg_pos := K.mul_pos hb2_k_pos hn
          exact False.elim (K.pos_not_zero (K.pos_add hpos_prod (K.pos_congr (K.mul_neg _ _) hneg_pos)) (K.add_neg_self _))
      have hr2_lt_s2 : K.lt (K.mul (K.ofQRat r) (K.ofQRat r)) (K.mul s s) :=
        K.lt_congr (K.eq_refl _) (K.eq_symm hs_sq) ((K.lt_iff_pos_sub _ _).mpr hsq_pos)
      exact (K.lt_iff_pos_sub _ _).mp (K.lt_of_sq_lt_sq (Or.inl hs_pos) hr2_lt_s2)
    have hfactor : K.eq (K.sub (K.ofNat d) (K.mul (K.ofQRat r) (K.ofQRat r)))
                        (K.mul (K.sub s (K.ofQRat r)) (K.add s (K.ofQRat r))) :=
      K.eq_trans (K.sub_congr (K.eq_symm hs_sq) (K.eq_refl _)) (ext_diff_sq K s (K.ofQRat r))
    have hprod_lt : K.lt (K.mul (K.ofNat (b * b)) (K.sub (K.ofNat d) (K.mul (K.ofQRat r) (K.ofQRat r))))
                         (K.mul (K.ofNat (2 * d * (b * b))) (K.sub s (K.ofQRat r))) := by
      have h1 := K.mul_lt_mul_of_pos_left hb2_k_pos (K.mul_lt_mul_of_pos_left hs_sub_r_pos hsr_lt_2d)
      have hR : K.eq (K.mul (K.ofNat (b * b)) (K.mul (K.sub s (K.ofQRat r)) (K.ofNat (2 * d))))
                     (K.mul (K.ofNat (2 * d * (b * b))) (K.sub s (K.ofQRat r))) :=
        K.eq_trans (K.mul_congr (K.eq_refl _) (K.mul_comm _ _))
          (K.eq_trans (K.eq_symm (K.mul_assoc _ _ _))
            (K.mul_congr (K.eq_trans (K.mul_comm _ _) (K.eq_symm (K.ofNat_mul (2 * d) (b * b)))) (K.eq_refl _)))
      exact K.lt_congr (K.mul_congr (K.eq_refl _) (K.eq_symm hfactor)) hR h1
    have hfinal := K.lt_of_le_of_lt hdiff_k_ge1 hprod_lt
    have hfinal' : K.lt (K.mul (K.ofQRat floorQ) (K.ofNat (2 * d * (b * b))))
                        (K.mul (K.sub s (K.ofQRat r)) (K.ofNat (2 * d * (b * b)))) :=
      K.lt_congr (K.eq_trans (K.eq_symm h2db2_mul_floor) (K.mul_comm _ _)) (K.mul_comm _ _) hfinal
    exact (K.mul_lt_mul_of_pos_right_iff h2db2_k_pos).mp hfinal'
  | Or.inr (Or.inr ⟨k, hk⟩) =>
    -- d*(b*b) + (k+1) = a*a => 1 <= a*a - d*(b*b) = b^2 * (r^2 - d) = b^2 * (r - s) * (r + s) < b^2 * (r - s) * (2*d)
    right
    have hdiff_ge1 : QRatField.le QRat.one (QRat.mul (QRat.ofNat (b * b)) (QRat.sub (QRat.mul r r) (QRat.ofNat d))) := by
      have h1 : QRat.eq (QRat.mul (QRat.ofNat (b * b)) (QRat.sub (QRat.mul r r) (QRat.ofNat d)))
                        (QRat.ofNat (k + 1)) := by
        have t1 := QRatField.mul_sub (QRat.ofNat (b * b)) (QRat.mul r r) (QRat.ofNat d)
        have t2 : QRat.eq (QRat.mul (QRat.ofNat (b * b)) (QRat.ofNat d)) (QRat.ofNat (d * (b * b))) :=
          QRat.eq_trans (QRat.mul_comm _ _) (QRat.eq_symm (QRat.ofNat_mul d (b * b)))
        have t3 : QRat.eq (QRat.sub (QRat.ofNat (a * a)) (QRat.ofNat (d * (b * b)))) (QRat.ofNat (k + 1)) := by
          rw [← hk]
          exact QRat.eq_trans (QRat.sub_congr (QRat.ofNat_add (d * (b * b)) (k + 1)) (QRat.eq_refl _))
            (QRat.eq_trans (QRat.add_congr (QRat.add_comm _ _) (QRat.eq_refl _))
              (QRatField.add_sub_cancel (QRat.ofNat (k + 1)) (QRat.ofNat (d * (b * b)))))
        exact QRat.eq_trans t1 (QRat.eq_trans (QRat.sub_congr hbr2 t2) t3)
      have h1le : QRatField.le QRat.one (QRat.ofNat (k + 1)) :=
        match k with
        | 0 => QRatField.le_refl QRat.one
        | j + 1 => Or.inl ((QRat.ofNat_lt_iff 1 (j + 2)).mpr ⟨j, by rw [nat_succ_add, nat_zero_add, nat_add_comm]⟩)
      exact QRatField.le_congr (QRat.eq_refl QRat.one) (QRat.eq_symm h1) h1le
    have hdiff_k_ge1 : K.le K.one (K.mul (K.ofNat (b * b)) (K.sub (K.mul (K.ofQRat r) (K.ofQRat r)) (K.ofNat d))) := by
      have htransfer : K.le (K.ofQRat QRat.one)
                            (K.ofQRat (QRat.mul (QRat.ofNat (b * b)) (QRat.sub (QRat.mul r r) (QRat.ofNat d)))) :=
        match hdiff_ge1 with
        | Or.inl hlt => Or.inl ((K.ofQRat_lt _ _).mp hlt)
        | Or.inr heq => Or.inr (K.ofQRat_congr heq)
      have hR : K.eq (K.ofQRat (QRat.mul (QRat.ofNat (b * b)) (QRat.sub (QRat.mul r r) (QRat.ofNat d))))
                     (K.mul (K.ofNat (b * b)) (K.sub (K.mul (K.ofQRat r) (K.ofQRat r)) (K.ofNat d))) :=
        K.eq_trans (K.ofQRat_mul _ _)
          (K.mul_congr (K.eq_refl _)
            (K.eq_trans (K.ofQRat_sub _ _) (K.sub_congr (K.ofQRat_mul r r) (K.eq_refl _))))
      exact K.le_congr K.ofQRat_one hR htransfer
    have hr_sub_s_pos : K.Pos (K.sub (K.ofQRat r) s) := by
      have hsq_pos : K.Pos (K.sub (K.mul (K.ofQRat r) (K.ofQRat r)) (K.ofNat d)) := by
        have hpos_prod := K.lt_of_lt_of_le K.zero_lt_one hdiff_k_ge1
        match K.pos_trichotomy (K.sub (K.mul (K.ofQRat r) (K.ofQRat r)) (K.ofNat d)) with
        | Or.inl hp => exact hp
        | Or.inr (Or.inl h0) =>
          exact False.elim (K.pos_not_zero hpos_prod (K.eq_trans (K.mul_congr (K.eq_refl _) h0) (K.mul_zero _)))
        | Or.inr (Or.inr hn) =>
          have hneg_pos := K.mul_pos hb2_k_pos hn
          exact False.elim (K.pos_not_zero (K.pos_add hpos_prod (K.pos_congr (K.mul_neg _ _) hneg_pos)) (K.add_neg_self _))
      have hs2_lt_r2 : K.lt (K.mul s s) (K.mul (K.ofQRat r) (K.ofQRat r)) :=
        K.lt_congr (K.eq_symm hs_sq) (K.eq_refl _) ((K.lt_iff_pos_sub _ _).mpr hsq_pos)
      exact (K.lt_iff_pos_sub _ _).mp (K.lt_of_sq_lt_sq (Or.inl ((K.ofQRat_pos_iff r).mpr hr_pos)) hs2_lt_r2)
    have hfactor : K.eq (K.sub (K.mul (K.ofQRat r) (K.ofQRat r)) (K.ofNat d))
                        (K.mul (K.sub (K.ofQRat r) s) (K.add (K.ofQRat r) s)) :=
      K.eq_trans (K.sub_congr (K.eq_refl _) (K.eq_symm hs_sq)) (ext_diff_sq K (K.ofQRat r) s)
    have hrs_lt_2d : K.lt (K.add (K.ofQRat r) s) (K.ofNat (2 * d)) :=
      K.lt_congr (K.add_comm s (K.ofQRat r)) (K.eq_refl _) hsr_lt_2d
    have hprod_lt : K.lt (K.mul (K.ofNat (b * b)) (K.sub (K.mul (K.ofQRat r) (K.ofQRat r)) (K.ofNat d)))
                         (K.mul (K.ofNat (2 * d * (b * b))) (K.sub (K.ofQRat r) s)) := by
      have h1 := K.mul_lt_mul_of_pos_left hb2_k_pos (K.mul_lt_mul_of_pos_left hr_sub_s_pos hrs_lt_2d)
      have hR : K.eq (K.mul (K.ofNat (b * b)) (K.mul (K.sub (K.ofQRat r) s) (K.ofNat (2 * d))))
                     (K.mul (K.ofNat (2 * d * (b * b))) (K.sub (K.ofQRat r) s)) :=
        K.eq_trans (K.mul_congr (K.eq_refl _) (K.mul_comm _ _))
          (K.eq_trans (K.eq_symm (K.mul_assoc _ _ _))
            (K.mul_congr (K.eq_trans (K.mul_comm _ _) (K.eq_symm (K.ofNat_mul (2 * d) (b * b)))) (K.eq_refl _)))
      exact K.lt_congr (K.mul_congr (K.eq_refl _) (K.eq_symm hfactor)) hR h1
    have hfinal := K.lt_of_le_of_lt hdiff_k_ge1 hprod_lt
    have hfinal' : K.lt (K.mul (K.ofQRat floorQ) (K.ofNat (2 * d * (b * b))))
                        (K.mul (K.sub (K.ofQRat r) s) (K.ofNat (2 * d * (b * b)))) :=
      K.lt_congr (K.eq_trans (K.eq_symm h2db2_mul_floor) (K.mul_comm _ _)) (K.mul_comm _ _) hfinal
    exact (K.mul_lt_mul_of_pos_right_iff h2db2_k_pos).mp hfinal'

/-! ## Section 2: Discrete polynomial cut resolution without R or LLPO -/

def cutPoly (F : OrderedSetoidField) (d : Nat) (x : F.K) : F.K :=
  F.sub (F.mul x x) (F.ofNat d)

theorem field_cut_open (F : OrderedSetoidField) {d : Nat} (hnd : F.NoFieldSqrt d) :
    F.lt (cutPoly F d F.one) F.zero ∧
    F.lt F.zero (cutPoly F d (F.ofNat d)) ∧
    ∀ x : F.K, ¬ F.eq (cutPoly F d x) F.zero := by
  have hd1 : NatLt 1 d := F.noFieldSqrt_gt_one hnd
  have hd0 : NatLt 0 d := F.noFieldSqrt_pos hnd
  refine ⟨?_, ?_, ?_⟩
  · -- 1*1 - d < 0 since 1 < d
    have h1lt : F.lt (F.mul F.one F.one) (F.ofNat d) :=
      F.lt_congr (F.eq_trans F.ofQRat_one (F.eq_symm (F.mul_one F.one))) (F.eq_refl _)
        (F.ofNat_lt hd1)
    have hp := (F.lt_iff_pos_sub (F.mul F.one F.one) (F.ofNat d)).mp h1lt
    exact (F.neg_pos_iff (cutPoly F d F.one)).mp (F.pos_congr (F.eq_symm (F.neg_sub _ _)) hp)
  · -- 0 < d*d - d since d < d*d
    have hlt : F.lt (F.ofNat d) (F.mul (F.ofNat d) (F.ofNat d)) :=
      F.lt_congr (F.eq_refl _) (F.ofNat_mul d d) (F.ofNat_lt (nat_lt_sq_of_gt_one hd1))
    exact (F.lt_iff_pos_sub _ _).mp hlt
  · intro x h0
    have hsq : F.eq (F.mul x x) (F.ofNat d) :=
      F.eq_trans (F.eq_symm (F.sub_add_cancel (F.mul x x) (F.ofNat d)))
        (F.eq_trans (F.add_congr h0 (F.eq_refl _)) (F.zero_add _))
    exact hnd x hsq

/-- `x^2 - d` changes sign on `QRat` with no rational root, yet resolves cleanly in `QExt`
    at 0 axioms without `R` or `LLPO`. -/
theorem qext_cut_resolved {d : Nat} (hnd : QRatField.NoFieldSqrt d) :
    (QExt QRatField d hnd).eq
      (cutPoly (QExt QRatField d hnd) d (ExtPair.gen QRatField))
      (QExt QRatField d hnd).zero := by
  let K := QExt QRatField d hnd
  exact K.eq_trans (K.sub_congr (ExtPair.gen_mul_gen QRatField d) (K.eq_refl _)) (K.sub_self _)

/-- Even after resolving `x^2 - d1`, an independent cut `x^2 - d2` remains open in `QExt Q d1`. -/
theorem qext_second_cut_still_open {d1 d2 : Nat}
    (h1 : QRatField.NoFieldSqrt d1) (h2 : QRatField.NoFieldSqrt d2)
    (h12 : QRatField.NoFieldSqrt (d1 * d2)) :
    let K1 := QExt QRatField d1 h1
    K1.lt (cutPoly K1 d2 K1.one) K1.zero ∧
    K1.lt K1.zero (cutPoly K1 d2 (K1.ofNat d2)) ∧
    ∀ x : K1.K, ¬ K1.eq (cutPoly K1 d2 x) K1.zero :=
  field_cut_open (QExt QRatField d1 h1) (noFieldSqrt_lift QRatField h1 h2 h12)

/-! ## Section 3: Exact norm-1 opposed contraction without equilibrium (Pell units) -/

/-- Brahmagupta-Fibonacci multiplicativity of the quadratic norm (0 axioms). -/
theorem extPair_norm_mul (F : OrderedSetoidField) (d : Nat) (x y : ExtPair F.K) :
    F.eq (ExtPair.norm F d (ExtPair.mul F d x y))
         (F.mul (ExtPair.norm F d x) (ExtPair.norm F d y)) := by
  let D := F.ofNat d
  let a := F.mul x.u y.u
  let b := F.mul D (F.mul x.v y.v)
  let c := F.mul x.u y.v
  let e := F.mul x.v y.u
  -- (a + b)^2 - D*(c + e)^2 = (a^2 + 2ab + b^2) - (D c^2 + 2 D c e + D e^2)
  -- Notice 2*a*b = 2*D*c*e, so cross terms cancel identically!
  have hab_eq_dce : F.eq (F.mul a b) (F.mul D (F.mul c e)) := by
    have t1 : F.eq (F.mul a b) (F.mul D (F.mul (F.mul x.u y.u) (F.mul x.v y.v))) :=
      F.mul_left_comm a D (F.mul x.v y.v)
    have t2 : F.eq (F.mul (F.mul x.u y.u) (F.mul x.v y.v)) (F.mul c e) :=
      F.eq_trans (F.mul_mul_mul_comm x.u y.u x.v y.v)
        (F.eq_trans (F.mul_congr (F.eq_refl _) (F.mul_comm y.u y.v))
          (F.eq_symm (F.mul_mul_mul_comm x.u y.v x.v y.u)))
    -- Direct 4-way swap: (xu*yu)*(xv*yv) = (xu*yv)*(xv*yu)
    have t2' : F.eq (F.mul (F.mul x.u y.u) (F.mul x.v y.v)) (F.mul c e) :=
      F.eq_trans (F.mul_assoc x.u y.u (F.mul x.v y.v))
        (F.eq_trans (F.mul_congr (F.eq_refl x.u)
            (F.eq_trans (F.mul_left_comm y.u x.v y.v)
              (F.eq_trans (F.mul_congr (F.eq_refl x.v) (F.mul_comm y.u y.v))
                (F.mul_left_comm x.v y.v y.u))))
          (F.eq_symm (F.mul_assoc x.u y.v (F.mul x.v y.u))))
    exact F.eq_trans t1 (F.mul_congr (F.eq_refl D) t2')
  have hL : F.eq (ExtPair.norm F d (ExtPair.mul F d x y))
                 (F.sub (F.add (F.mul a a) (F.mul b b))
                        (F.add (F.mul D (F.mul c c)) (F.mul D (F.mul e e)))) := by
    have s1 := F.sq_add a b
    have s2 := F.eq_trans (F.mul_congr (F.eq_refl D) (F.sq_add c e))
      (F.eq_trans (F.mul_add D _ _) (F.add_congr (F.mul_add D _ _) (F.eq_refl _)))
    have hmid : F.eq (F.mul (F.ofNat 2) (F.mul a b)) (F.mul D (F.mul (F.ofNat 2) (F.mul c e))) :=
      F.eq_trans (F.mul_congr (F.eq_refl _) hab_eq_dce) (F.mul_left_comm (F.ofNat 2) D (F.mul c e))
    -- (a^2 + 2ab + b^2) - (Dc^2 + 2Dce + De^2) = ((a^2 + b^2) + 2ab) - ((Dc^2 + De^2) + 2ab) = (a^2 + b^2) - (Dc^2 + De^2)
    have r1 : F.eq (F.add (F.add (F.mul a a) (F.mul (F.ofNat 2) (F.mul a b))) (F.mul b b))
                   (F.add (F.add (F.mul a a) (F.mul b b)) (F.mul (F.ofNat 2) (F.mul a b))) :=
      F.eq_trans (F.add_assoc _ _ _)
        (F.eq_trans (F.add_congr (F.eq_refl _) (F.add_comm _ _)) (F.eq_symm (F.add_assoc _ _ _)))
    have r2 : F.eq (F.add (F.add (F.mul D (F.mul c c)) (F.mul D (F.mul (F.ofNat 2) (F.mul c e)))) (F.mul D (F.mul e e)))
                   (F.add (F.add (F.mul D (F.mul c c)) (F.mul D (F.mul e e))) (F.mul (F.ofNat 2) (F.mul a b))) :=
      F.eq_trans (F.add_assoc _ _ _)
        (F.eq_trans (F.add_congr (F.eq_refl _) (F.add_comm _ _))
          (F.eq_trans (F.eq_symm (F.add_assoc _ _ _)) (F.add_congr (F.eq_refl _) (F.eq_symm hmid))))
    have hsub_cancel : ∀ p q t : F.K, F.eq (F.sub (F.add p t) (F.add q t)) (F.sub p q) := fun p q t =>
      F.eq_trans (F.add_congr (F.eq_refl _) (F.neg_add q t))
        (F.eq_trans (F.add_add_add_comm p t (F.neg q) (F.neg t))
          (F.eq_trans (F.add_congr (F.eq_refl _) (F.add_neg_self t)) (F.add_zero _)))
    exact F.eq_trans (F.sub_congr (F.eq_trans s1 r1) (F.eq_trans s2 r2)) (hsub_cancel _ _ _)
  -- Expand RHS: (xu^2 - D xv^2)*(yu^2 - D yv^2) = (a^2 + b^2) - (D c^2 + D e^2)
  have hR : F.eq (F.mul (ExtPair.norm F d x) (ExtPair.norm F d y))
                 (F.sub (F.add (F.mul a a) (F.mul b b))
                        (F.add (F.mul D (F.mul c c)) (F.mul D (F.mul e e)))) := by
    let xu2 := F.mul x.u x.u
    let xv2 := F.mul D (F.mul x.v x.v)
    let yu2 := F.mul y.u y.u
    let yv2 := F.mul D (F.mul y.v y.v)
    have h1 := F.eq_trans (F.sub_mul xu2 xv2 (F.sub yu2 yv2))
      (F.sub_congr (F.mul_sub xu2 yu2 yv2) (F.mul_sub xv2 yu2 yv2))
    -- (xu2*yu2 - xu2*yv2) - (xv2*yu2 - xv2*yv2) = (xu2*yu2 + xv2*yv2) - (xu2*yv2 + xv2*yu2)
    have hregroup : ∀ p q r s : F.K,
        F.eq (F.sub (F.sub p q) (F.sub r s)) (F.sub (F.add p s) (F.add q r)) := fun p q r s =>
      F.eq_trans (F.add_congr (F.eq_refl _) (F.neg_sub r s))
        (F.eq_trans (F.add_add_add_comm p (F.neg q) s (F.neg r))
          (F.add_congr (F.eq_refl _) (F.eq_symm (F.neg_add q r))))
    have haa : F.eq (F.mul xu2 yu2) (F.mul a a) := F.mul_mul_mul_comm x.u x.u y.u y.u
    have hbb : F.eq (F.mul xv2 yv2) (F.mul b b) :=
      F.eq_trans (F.mul_mul_mul_comm D (F.mul x.v x.v) D (F.mul y.v y.v))
        (F.eq_trans (F.mul_congr (F.eq_refl _) (F.mul_mul_mul_comm x.v x.v y.v y.v))
          (F.eq_symm (F.mul_mul_mul_comm D (F.mul x.v y.v) D (F.mul x.v y.v))))
    have hcc : F.eq (F.mul xu2 yv2) (F.mul D (F.mul c c)) :=
      F.eq_trans (F.mul_left_comm xu2 D (F.mul y.v y.v))
        (F.mul_congr (F.eq_refl D) (F.mul_mul_mul_comm x.u x.u y.v y.v))
    have hee : F.eq (F.mul xv2 yu2) (F.mul D (F.mul e e)) :=
      F.eq_trans (F.mul_assoc D (F.mul x.v x.v) yu2)
        (F.mul_congr (F.eq_refl D) (F.mul_mul_mul_comm x.v x.v y.u y.u))
    exact F.eq_trans h1 (F.eq_trans (hregroup _ _ _ _)
      (F.sub_congr (F.add_congr haa hbb) (F.add_congr hcc hee)))
  exact F.eq_trans hL (F.eq_symm hR)

/-- Exact integer exponentiation in QExt (zero NatOps). -/
def extPow (F : OrderedSetoidField) (d : Nat) (x : ExtPair F.K) : Nat → ExtPair F.K
  | 0 => ExtPair.one F
  | n + 1 => ExtPair.mul F d x (extPow F d x n)

theorem extPair_mul_conj (F : OrderedSetoidField) (d : Nat) (x : ExtPair F.K) :
    ExtPair.eq F (ExtPair.mul F d x (ExtPair.conj F x)) (ExtPair.emb F (ExtPair.norm F d x)) := by
  let D := F.ofNat d
  constructor
  · exact F.add_congr (F.eq_refl _)
      (F.eq_trans (F.mul_congr (F.eq_refl D) (F.mul_neg x.v x.v)) (F.mul_neg D (F.mul x.v x.v)))
  · exact F.eq_trans (F.add_congr (F.mul_neg x.u x.v) (F.mul_comm x.v x.u)) (F.neg_add_self (F.mul x.u x.v))

/-- Exact norm-1 Pell unit contraction theorem (0 axioms, 0 NatOps):
    For any Pell unit `u^2 = d * v^2 + 1` (`u >= 2, v >= 1`), the opposed conjugate powers
    `epsBar^n = (u - v*sqrt(d))^n` satisfy at EVERY tick `n`:
      1. Exact norm conservation: `norm(epsBar^n) = 1` (zero ground dump)
      2. Exact invertibility: `eps^n * epsBar^n = 1` (zero information loss)
      3. Never reaches equilibrium: `0 < epsBar^n` (never equals 0)
      4. Strict inward contraction forever: `epsBar^(n+1) < epsBar^n`
      5. Shrinks strictly below `1 / 2^(n+1)` for every `n`. -/
theorem pell_contraction_conserves_norm {d u v : Nat}
    (hnd : QRatField.NoFieldSqrt d) (hu : NatLt 1 u) (hv : NatLt 0 v)
    (hpell : u * u = d * (v * v) + 1) :
    let K := QExt QRatField d hnd
    let eps : K.K := ⟨QRat.ofNat u, QRat.ofNat v⟩
    let epsBar : K.K := ExtPair.conj QRatField eps
    (∀ n : Nat, QRat.eq (ExtPair.norm QRatField d (extPow QRatField d epsBar n)) QRat.one) ∧
    (∀ n : Nat, K.eq (K.mul (extPow QRatField d eps n) (extPow QRatField d epsBar n)) K.one) ∧
    (∀ n : Nat, K.Pos (extPow QRatField d epsBar n)) ∧
    (∀ n : Nat, K.lt (extPow QRatField d epsBar (n + 1)) (extPow QRatField d epsBar n)) ∧
    (∀ n : Nat, K.lt (extPow QRatField d epsBar (n + 1)) (K.ofQRat (invPow2 (n + 1)))) := by
  let K := QExt QRatField d hnd
  let eps : K.K := ⟨QRat.ofNat u, QRat.ofNat v⟩
  let epsBar : K.K := ExtPair.conj QRatField eps
  -- 1. norm(eps) = 1 and norm(epsBar) = 1
  have hnorm_eps : QRat.eq (ExtPair.norm QRatField d eps) QRat.one := by
    show QRat.eq (QRat.sub (QRat.mul (QRat.ofNat u) (QRat.ofNat u))
                           (QRat.mul (QRat.ofNat d) (QRat.mul (QRat.ofNat v) (QRat.ofNat v)))) QRat.one
    have h1 : QRat.eq (QRat.mul (QRat.ofNat u) (QRat.ofNat u)) (QRat.ofNat (d * (v * v) + 1)) := by
      rw [← hpell]; exact QRat.eq_symm (QRat.ofNat_mul u u)
    have h2 : QRat.eq (QRat.mul (QRat.ofNat d) (QRat.mul (QRat.ofNat v) (QRat.ofNat v)))
                      (QRat.ofNat (d * (v * v))) :=
      QRat.eq_trans (QRat.mul_congr (QRat.eq_refl _) (QRat.eq_symm (QRat.ofNat_mul v v)))
        (QRat.eq_symm (QRat.ofNat_mul d (v * v)))
    exact QRat.eq_trans (QRat.sub_congr h1 h2)
      (QRat.eq_trans (QRat.sub_congr (QRat.ofNat_add (d * (v * v)) 1) (QRat.eq_refl _))
        (QRat.eq_trans (QRat.add_congr (QRat.add_comm _ _) (QRat.eq_refl _))
          (QRatField.add_sub_cancel QRat.one (QRat.ofNat (d * (v * v))))))
  have hnorm_epsBar : QRat.eq (ExtPair.norm QRatField d epsBar) QRat.one :=
    QRat.eq_trans
      (QRat.sub_congr (QRat.eq_refl _)
        (QRat.mul_congr (QRat.eq_refl _) (QRatField.neg_mul_neg (QRat.ofNat v) (QRat.ofNat v))))
      hnorm_eps
  have hmul_1 : K.eq (K.mul eps epsBar) K.one :=
    ExtPair.eq_trans QRatField (extPair_mul_conj QRatField d eps) ⟨hnorm_eps, QRat.eq_refl QRat.zero⟩
  have hnorm_one : QRat.eq (ExtPair.norm QRatField d (ExtPair.one QRatField)) QRat.one :=
    QRat.eq_trans (QRat.sub_congr (QRat.mul_one QRat.one)
      (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl _) (QRatField.mul_zero QRat.zero)) (QRatField.mul_zero _)))
      (QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) QRatField.neg_zero) (QRat.add_zero QRat.one))
  -- Prove norm conservation by induction on n
  have hpow_norm : ∀ n : Nat, QRat.eq (ExtPair.norm QRatField d (extPow QRatField d epsBar n)) QRat.one := by
    intro n
    induction n with
    | zero => exact hnorm_one
    | succ n' ih =>
      exact QRat.eq_trans (extPair_norm_mul QRatField d epsBar (extPow QRatField d epsBar n'))
        (QRat.eq_trans (QRat.mul_congr hnorm_epsBar ih) (QRat.mul_one QRat.one))
  -- Prove exact invertibility eps^n * epsBar^n = 1 by induction on n
  have hpow_inv : ∀ n : Nat, K.eq (K.mul (extPow QRatField d eps n) (extPow QRatField d epsBar n)) K.one := by
    intro n
    induction n with
    | zero => exact K.mul_one K.one
    | succ n' ih =>
      exact K.eq_trans (K.mul_mul_mul_comm eps (extPow QRatField d eps n') epsBar (extPow QRatField d epsBar n'))
        (K.eq_trans (K.mul_congr hmul_1 ih) (K.mul_one K.one))
  -- Prove eps > 2 and epsBar > 0 and epsBar < 1/2
  have hu_pos : QRatField.Pos (QRat.ofNat u) := QRatField.ofNat_pos (natLt_trans (nat_zero_lt_succ 0) hu)
  have hv_pos : QRatField.Pos (QRat.ofNat v) := QRatField.ofNat_pos hv
  have heps_gt2 : K.lt (K.ofNat 2) eps := by
    have hu_ge2 : QRatField.le (QRat.ofNat 2) (QRat.ofNat u) :=
      match hu with
      | ⟨0, h0⟩ => Or.inr (by rw [← h0]; exact QRat.eq_refl _)
      | ⟨k + 1, hk⟩ => Or.inl ((QRat.ofNat_lt_iff 2 u).mpr ⟨k, by rw [← hk, nat_succ_add, nat_add_assoc]⟩)
    -- eps - 2 = (u - 2, v) with u - 2 >= 0 and v > 0
    have hsub : ExtPair.eq QRatField (ExtPair.sub QRatField eps (K.ofNat 2))
                                     ⟨QRat.sub (QRat.ofNat u) (QRat.ofNat 2), QRat.ofNat v⟩ :=
      ⟨QRat.eq_refl _, QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) QRatField.neg_zero) (QRat.add_zero _)⟩
    have hu2_nn : QRatField.nonneg (QRat.sub (QRat.ofNat u) (QRat.ofNat 2)) :=
      match hu_ge2 with
      | Or.inl hlt => Or.inl ((QRatField.lt_iff_pos_sub _ _).mp hlt)
      | Or.inr heq => Or.inr (QRat.eq_trans (QRat.sub_congr (QRat.eq_symm heq) (QRat.eq_refl _)) (QRat.sub_self _))
    exact ExtPair.pos_congr QRatField d (ExtPair.eq_symm QRatField hsub)
      (Or.inl ⟨hu2_nn, Or.inl hv_pos, Or.inr hv_pos⟩)
  have heps_pos : K.Pos eps := K.lt_trans (K.ofNat_pos (nat_zero_lt_succ 1)) heps_gt2
  have hepsBar_pos : K.Pos epsBar := by
    match K.pos_trichotomy epsBar with
    | Or.inl hp => exact hp
    | Or.inr (Or.inl h0) =>
      have h10 : K.eq K.one K.zero :=
        K.eq_trans (K.eq_symm hmul_1) (K.eq_trans (K.mul_congr (K.eq_refl _) h0) (K.mul_zero eps))
      exact False.elim (K.pos_not_zero K.zero_lt_one h10)
    | Or.inr (Or.inr hn) =>
      have hneg1 : K.Pos (K.neg K.one) :=
        K.pos_congr (K.eq_trans (K.mul_neg eps epsBar) (K.neg_congr hmul_1)) (K.mul_pos heps_pos hn)
      exact False.elim (K.pos_not_zero (K.pos_add K.zero_lt_one hneg1) (K.add_neg_self K.one))
  have hepsBar_lt_half : K.lt epsBar (K.ofQRat (invPow2 1)) := by
    -- 2 * epsBar < eps * epsBar = 1 = 2 * (1/2), cancel 2 > 0
    have h1 : K.lt (K.mul (K.ofNat 2) epsBar) K.one :=
      K.lt_congr (K.eq_refl _) hmul_1 (K.mul_lt_mul_of_pos_right hepsBar_pos heps_gt2)
    have h2 : K.eq (K.mul (K.ofNat 2) (K.ofQRat (invPow2 1))) K.one :=
      K.eq_trans (K.two_mul (K.ofQRat (invPow2 1)))
        (K.eq_trans (K.eq_symm (K.ofQRat_add (invPow2 1) (invPow2 1)))
          (K.eq_trans (K.ofQRat_congr (invPow2_add_self 0)) K.ofQRat_one))
    have h3 : K.lt (K.mul epsBar (K.ofNat 2)) (K.mul (K.ofQRat (invPow2 1)) (K.ofNat 2)) :=
      K.lt_congr (K.mul_comm _ _) (K.eq_trans (K.eq_symm h2) (K.mul_comm _ _)) h1
    exact (K.mul_lt_mul_of_pos_right_iff (K.ofNat_pos (nat_zero_lt_succ 1))).mp h3
  have hepsBar_lt_one : K.lt epsBar K.one :=
    K.lt_trans hepsBar_lt_half
      (K.lt_congr (K.eq_refl _) K.ofQRat_one ((K.ofQRat_lt (invPow2 1) QRat.one).mp (invPow2_succ_lt 0)))
  -- Prove epsBar^n > 0 for all n
  have hpow_pos : ∀ n : Nat, K.Pos (extPow QRatField d epsBar n) := by
    intro n
    induction n with
    | zero => exact K.zero_lt_one
    | succ n' ih => exact K.mul_pos hepsBar_pos ih
  -- Prove epsBar^(n+1) < epsBar^n for all n
  have hpow_dec : ∀ n : Nat, K.lt (extPow QRatField d epsBar (n + 1)) (extPow QRatField d epsBar n) := by
    intro n
    exact K.lt_congr (K.eq_refl _) (K.one_mul (extPow QRatField d epsBar n))
      (K.mul_lt_mul_of_pos_right (hpow_pos n) hepsBar_lt_one)
  -- Prove epsBar^(n+1) < invPow2 (n+1) for all n
  have hpow_lt : ∀ n : Nat, K.lt (extPow QRatField d epsBar (n + 1)) (K.ofQRat (invPow2 (n + 1))) := by
    intro n
    induction n with
    | zero =>
      exact K.lt_congr (K.eq_symm (K.mul_one epsBar)) (K.eq_refl _) hepsBar_lt_half
    | succ n' ih =>
      have h1 := K.mul_lt_mul_of_pos_left hepsBar_pos ih
      have h2 := K.mul_lt_mul_of_pos_right
        ((K.ofQRat_pos_iff (invPow2 (n' + 1))).mpr (invPow2_pos (n' + 1))) hepsBar_lt_half
      have hq_half : QRat.eq (QRat.mul (invPow2 1) (invPow2 (n' + 1))) (invPow2 (n' + 2)) := by
        have h2a : QRat.eq (QRat.mul twoQ (QRat.mul (invPow2 1) (invPow2 (n' + 1)))) (invPow2 (n' + 1)) :=
          QRat.eq_trans (QRat.eq_symm (QRat.mul_assoc twoQ (invPow2 1) (invPow2 (n' + 1))))
            (QRat.eq_trans (QRat.mul_congr (QRat.eq_trans (QRatField.two_mul (invPow2 1)) (invPow2_add_self 0)) (QRat.eq_refl _))
              (QRatField.one_mul _))
        have h2b : QRat.eq (QRat.mul twoQ (invPow2 (n' + 2))) (invPow2 (n' + 1)) :=
          QRat.eq_trans (QRatField.two_mul (invPow2 (n' + 2))) (invPow2_add_self (n' + 1))
        have hdiff0 : QRat.eq (QRat.mul twoQ (QRat.sub (QRat.mul (invPow2 1) (invPow2 (n' + 1))) (invPow2 (n' + 2)))) QRat.zero :=
          QRat.eq_trans (QRatField.mul_sub twoQ _ _)
            (QRat.eq_trans (QRat.sub_congr h2a h2b) (QRat.sub_self _))
        have hsub0 : QRat.eq (QRat.sub (QRat.mul (invPow2 1) (invPow2 (n' + 1))) (invPow2 (n' + 2))) QRat.zero :=
          match QRatField.mul_eq_zero_iff.mp hdiff0 with
          | Or.inl h20 => False.elim (QRatField.pos_not_zero (QRatField.ofNat_pos (nat_zero_lt_succ 1)) h20)
          | Or.inr hs => hs
        exact QRat.eq_trans (QRat.eq_symm (QRatField.sub_add_cancel _ _))
          (QRat.eq_trans (QRat.add_congr hsub0 (QRat.eq_refl _)) (QRatField.zero_add _))
      have hk_half : K.eq (K.mul (K.ofQRat (invPow2 1)) (K.ofQRat (invPow2 (n' + 1))))
                          (K.ofQRat (invPow2 (n' + 2))) :=
        K.eq_trans (K.eq_symm (K.ofQRat_mul _ _)) (K.ofQRat_congr hq_half)
      exact K.lt_congr (K.eq_refl _) hk_half (K.lt_trans h1 h2)
  exact ⟨hpow_norm, hpow_inv, hpow_pos, hpow_dec, hpow_lt⟩

/-! ## Section 4: Zero-NatOps irrationality witnesses (2, 30, 33, 110) & Wave-Trap Pell instances -/

theorem nat_mul_cancel_left {M : Nat} (hM : NatLt 0 M) :
    ∀ {a b : Nat}, M * a = M * b → a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => by
    have hM0 : M = 0 := nat_eq_zero_of_add_eq_zero_right h.symm
    rw [hM0] at hM; exact False.elim (natLt_irrefl 0 hM)
  | a + 1, 0, h => by
    have hM0 : M = 0 := nat_eq_zero_of_add_eq_zero_right h
    rw [hM0] at hM; exact False.elim (natLt_irrefl 0 hM)
  | a + 1, b + 1, h => congrArg Nat.succ (nat_mul_cancel_left hM (nat_add_right_cancel h))

theorem nat_mul_ne_mul_add {M r : Nat} (hr0 : NatLt 0 r) (hrM : NatLt r M) :
    ∀ a b : Nat, M * a ≠ M * b + r
  | 0, 0, h => by
    have hr : r = 0 := Eq.trans (nat_zero_add r).symm h.symm
    rw [hr] at hr0; exact natLt_irrefl 0 hr0
  | 0, b + 1, h => by
    have hr : r = 0 := nat_eq_zero_of_add_eq_zero_right h.symm
    rw [hr] at hr0; exact natLt_irrefl 0 hr0
  | a + 1, 0, h => by
    have h1 : M * a + M = r := Eq.trans h (nat_zero_add r)
    have hle : NatLt (M * a + M) M := by rw [h1]; exact hrM
    match hle with
    | ⟨k, hk⟩ =>
      have heq : M + (M * a + (k + 1)) = M + 0 := by
        rw [nat_add_zero, nat_add_left_comm, ← nat_add_assoc]; exact hk
      exact nat_succ_ne_zero k (nat_eq_zero_of_add_eq_zero_right (nat_add_left_cancel heq))
  | a + 1, b + 1, h =>
    nat_mul_ne_mul_add hr0 hrM a b (nat_add_right_cancel (Eq.trans h (nat_add_right_comm (M * b) M r)))

theorem natLt_of_lt_of_lt_succ {a b c : Nat} (h1 : NatLt a b) (h2 : NatLt b (c + 1)) :
    NatLt a c := by
  match h1, h2 with
  | ⟨k1, hk1⟩, ⟨k2, hk2⟩ =>
    refine ⟨k1 + k2, nat_succ_inj ?_⟩
    rw [← hk2, ← hk1]
    rw [nat_add_assoc a (k1 + 1) (k2 + 1), nat_add_assoc k1 1 (k2 + 1),
        nat_add_left_comm 1 k2 1, ← nat_add_assoc k1 k2 (1 + 1),
        ← nat_add_assoc a (k1 + k2) (1 + 1), ← nat_add_assoc (a + (k1 + k2)) 1 1,
        nat_add_assoc a (k1 + k2) 1]

theorem noRatSqrt_of_prime_descent {M m : Nat} (hM : NatLt 1 M)
    (hsq : ∀ a t : Nat, a * a = M * t → ∃ a', a = M * a')
    (hmul : ∀ b t : Nat, m * (b * b) = M * t → ∃ b', b = M * b') :
    NoRatSqrt (M * m) := by
  have hM0 : NatLt 0 M := natLt_trans (nat_zero_lt_succ 0) hM
  have hbound : ∀ bound : Nat, ∀ a b : Nat, NatLt b bound → NatLt 0 b →
      a * a ≠ (M * m) * (b * b) := by
    intro bound
    induction bound with
    | zero =>
      intro a b hb _
      match hb with | ⟨k, hk⟩ => exact False.elim (nat_succ_ne_zero (b + k) hk)
    | succ bound' ih =>
      intro a b hb hb0 heq
      have h1 : a * a = M * (m * (b * b)) := Eq.trans heq (nat_mul_assoc M m (b * b))
      let ⟨a', ha'⟩ := hsq a (m * (b * b)) h1
      have h2 : M * (M * (a' * a')) = M * (m * (b * b)) := by
        have s1 : (M * a') * (M * a') = M * (M * (a' * a')) := by
          rw [nat_mul_assoc M a' (M * a'), nat_mul_left_comm a' M a', ← nat_mul_assoc M a' a']
        exact Eq.trans (Eq.trans s1.symm (by rw [← ha'])) h1
      have h3 : m * (b * b) = M * (a' * a') := (nat_mul_cancel_left hM0 h2).symm
      let ⟨b', hb'⟩ := hmul b (a' * a') h3
      have h4 : M * ((M * m) * (b' * b')) = M * (a' * a') := by
        have s1 : m * ((M * b') * (M * b')) = M * ((M * m) * (b' * b')) := by
          have t1 : (M * b') * (M * b') = M * (M * (b' * b')) := by
            rw [nat_mul_assoc M b' (M * b'), nat_mul_left_comm b' M b', ← nat_mul_assoc M b' b']
          rw [t1, nat_mul_left_comm m M (M * (b' * b')), nat_mul_left_comm m M (b' * b'),
              nat_mul_assoc M m (b' * b')]
        exact Eq.trans (Eq.trans s1.symm (by rw [← hb'])) h3
      have h5 : a' * a' = (M * m) * (b' * b') := (nat_mul_cancel_left hM0 h4).symm
      have hb'0 : NatLt 0 b' := by
        match b' with
        | 0 =>
          have hbzero : b = 0 := Eq.trans hb' (nat_mul_zero M)
          rw [hbzero] at hb0; exact False.elim (natLt_irrefl 0 hb0)
        | k + 1 => exact nat_zero_lt_succ k
      have hb'_lt_b : NatLt b' b := by
        match hM, hb'0 with
        | ⟨kM, hkM⟩, ⟨kb, hkb⟩ =>
          have hMeq : M = kM + 2 := by rw [← hkM, nat_succ_add, nat_zero_add, nat_add_comm]
          have hbeq : b' = kb + 1 := by rw [← hkb, nat_zero_add]
          refine ⟨kM * b' + kb, ?_⟩
          rw [hb', hMeq]
          have s1 : (kM + 2) * b' = kM * b' + (b' + b') := by
            rw [nat_add_mul, nat_succ_mul 1 b', nat_one_mul b']
          rw [s1, nat_add_assoc (kM * b') kb 1, ← hbeq, nat_add_left_comm b' (kM * b') b']
      exact ih a' b' (natLt_of_lt_of_lt_succ hb'_lt_b hb) hb'0 h5
  intro p q hq
  exact hbound (q + 1) p q ⟨0, rfl⟩ hq

theorem nat_mod2 : ∀ n : Nat, (∃ k, n = 2 * k) ∨ (∃ k, n = 2 * k + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | n + 1 =>
    match nat_mod2 n with
    | Or.inl ⟨k, hk⟩ => Or.inr ⟨k, congrArg Nat.succ hk⟩
    | Or.inr ⟨k, hk⟩ => Or.inl ⟨k + 1, by rw [hk]; rfl⟩

theorem nat_two_dvd_of_sq (a t : Nat) (h : a * a = 2 * t) : ∃ a', a = 2 * a' := by
  match nat_mod2 a with
  | Or.inl hk => exact hk
  | Or.inr ⟨k, hk⟩ =>
    have hsq : (2 * k + 1) * (2 * k + 1) = 2 * (2 * (k * k) + 2 * k) + 1 := by
      rw [nat_add_mul, nat_mul_add, nat_mul_one, nat_one_mul]
      rw [nat_mul_assoc 2 k (2 * k), nat_mul_left_comm k 2 k]
      rw [nat_add_assoc, ← nat_add_assoc (2 * k) (2 * k) 1]
      rw [← nat_add_assoc (2 * (2 * (k * k))) (2 * k + 2 * k) 1]
      rw [nat_mul_add 2 (2 * (k * k)) (2 * k), nat_succ_mul 1 (2 * k), nat_one_mul (2 * k)]
    rw [hk, hsq] at h
    exact False.elim (nat_mul_ne_mul_add (M := 2) (r := 1)
      (nat_zero_lt_succ 0) ⟨0, rfl⟩ t (2 * (k * k) + 2 * k) h.symm)

theorem noRatSqrt_two_mul_odd (k : Nat) : NoRatSqrt (2 * (2 * k + 1)) := by
  refine noRatSqrt_of_prime_descent (M := 2) (m := 2 * k + 1) ⟨0, rfl⟩ nat_two_dvd_of_sq ?_
  intro b t h
  match nat_mod2 b with
  | Or.inl hu => exact hu
  | Or.inr ⟨u, hu⟩ =>
    have hbb : b * b = 2 * (2 * (u * u) + 2 * u) + 1 := by
      rw [hu, nat_add_mul, nat_mul_add, nat_mul_one, nat_one_mul]
      rw [nat_mul_assoc 2 u (2 * u), nat_mul_left_comm u 2 u]
      rw [nat_add_assoc, ← nat_add_assoc (2 * u) (2 * u) 1]
      rw [← nat_add_assoc (2 * (2 * (u * u))) (2 * u + 2 * u) 1]
      rw [nat_mul_add 2 (2 * (u * u)) (2 * u), nat_succ_mul 1 (2 * u), nat_one_mul (2 * u)]
    let s := 2 * (u * u) + 2 * u
    have hlhs : (2 * k + 1) * (2 * s + 1) = 2 * (k * (2 * s + 1) + s) + 1 := by
      rw [nat_add_mul, nat_one_mul, nat_mul_assoc 2 k (2 * s + 1), ← nat_add_assoc,
          ← nat_mul_add 2 (k * (2 * s + 1)) s]
    exact False.elim (nat_mul_ne_mul_add (M := 2) (r := 1) (nat_zero_lt_succ 0) ⟨0, rfl⟩
      t (k * (2 * s + 1) + s) (Eq.trans h.symm (Eq.trans (congrArg (fun x => (2 * k + 1) * x) hbb) hlhs)))

theorem nat_mod3 : ∀ n : Nat, (∃ k, n = 3 * k) ∨ (∃ k, n = 3 * k + 1) ∨ (∃ k, n = 3 * k + 2)
  | 0 => Or.inl ⟨0, rfl⟩
  | n + 1 =>
    match nat_mod3 n with
    | Or.inl ⟨k, hk⟩ => Or.inr (Or.inl ⟨k, congrArg Nat.succ hk⟩)
    | Or.inr (Or.inl ⟨k, hk⟩) => Or.inr (Or.inr ⟨k, congrArg Nat.succ hk⟩)
    | Or.inr (Or.inr ⟨k, hk⟩) => Or.inl ⟨k + 1, by rw [hk]; rfl⟩

theorem nat_sq_mod3_non0 {a : Nat}
    (h : (∃ k, a = 3 * k + 1) ∨ (∃ k, a = 3 * k + 2)) :
    ∃ s, a * a = 3 * s + 1 := by
  match h with
  | Or.inl ⟨k, hk⟩ =>
    refine ⟨3 * (k * k) + 2 * k, ?_⟩
    rw [hk, nat_add_mul, nat_mul_add, nat_mul_one, nat_one_mul]
    rw [nat_mul_assoc 3 k (3 * k), nat_mul_left_comm k 3 k]
    rw [nat_add_assoc, ← nat_add_assoc (3 * k) (3 * k) 1]
    rw [← nat_add_assoc (3 * (3 * (k * k))) (3 * k + 3 * k) 1]
    rw [nat_mul_add 3 (3 * (k * k)) (2 * k), nat_mul_left_comm 3 2 k,
        nat_succ_mul 1 (3 * k), nat_one_mul (3 * k)]
  | Or.inr ⟨k, hk⟩ =>
    refine ⟨3 * (k * k) + 4 * k + 1, ?_⟩
    rw [hk, nat_add_mul, nat_mul_add, nat_mul_add]
    rw [nat_mul_assoc 3 k (3 * k), nat_mul_left_comm k 3 k]
    have h2 : (3 * k) * 2 + 2 * (3 * k) = 3 * (4 * k) := by
      rw [nat_mul_comm (3 * k) 2, nat_mul_left_comm 2 3 k, ← nat_mul_add 3 (2 * k) (2 * k)]
      rw [← nat_add_mul 2 2 k]
    rw [nat_add_assoc, ← nat_add_assoc ((3 * k) * 2) (2 * (3 * k)) (2 * 2), h2]
    rw [nat_mul_add 3 (3 * (k * k) + 4 * k) 1, nat_mul_add 3 (3 * (k * k)) (4 * k), nat_mul_one]
    rw [nat_add_assoc, nat_add_assoc]

theorem nat_three_dvd_of_sq (a t : Nat) (h : a * a = 3 * t) : ∃ a', a = 3 * a' := by
  match nat_mod3 a with
  | Or.inl hk => exact hk
  | Or.inr hnon0 =>
    let ⟨s, hs⟩ := nat_sq_mod3_non0 hnon0
    exact False.elim (nat_mul_ne_mul_add (M := 3) (r := 1)
      (nat_zero_lt_succ 0) ⟨1, rfl⟩ t s (Eq.trans h.symm hs))

theorem noRatSqrt_three_mul_non3 {k r : Nat} (hr0 : NatLt 0 r) (hr3 : NatLt r 3) :
    NoRatSqrt (3 * (3 * k + r)) := by
  refine noRatSqrt_of_prime_descent (M := 3) (m := 3 * k + r) ⟨1, rfl⟩ nat_three_dvd_of_sq ?_
  intro b t h
  match nat_mod3 b with
  | Or.inl hu => exact hu
  | Or.inr hnon0 =>
    let ⟨s, hs⟩ := nat_sq_mod3_non0 hnon0
    have hlhs : (3 * k + r) * (3 * s + 1) = 3 * (k * (3 * s + 1) + r * s) + r := by
      rw [nat_add_mul, nat_mul_add r (3 * s) 1, nat_mul_one r,
          nat_mul_assoc 3 k (3 * s + 1), nat_mul_left_comm r 3 s,
          ← nat_add_assoc, ← nat_mul_add 3 (k * (3 * s + 1)) (r * s)]
    exact False.elim (nat_mul_ne_mul_add (M := 3) (r := r) hr0 hr3 t (k * (3 * s + 1) + r * s)
      (Eq.trans h.symm (Eq.trans (congrArg (fun x => (3 * k + r) * x) hs) hlhs)))

theorem noRatSqrt_2 : NoRatSqrt 2 := noRatSqrt_two_mul_odd 0
theorem noRatSqrt_30 : NoRatSqrt 30 := noRatSqrt_two_mul_odd 7
theorem noRatSqrt_33 : NoRatSqrt 33 := noRatSqrt_three_mul_non3 (k := 3) (r := 2) (nat_zero_lt_succ 1) ⟨0, rfl⟩
theorem noRatSqrt_110 : NoRatSqrt 110 := noRatSqrt_two_mul_odd 27
theorem noRatSqrt_990 : NoRatSqrt 990 := noRatSqrt_two_mul_odd 247

/-- Wave-Trap leg d = 30, unit (11, 2) (11^2 = 30*2^2 + 1): exact norm-1 contraction without equilibrium. -/
theorem pell_30_contraction_conserves_norm :
    let K := QExt QRatField 30 (noRatSqrt_qrat noRatSqrt_30)
    let eps : K.K := ⟨QRat.ofNat 11, QRat.ofNat 2⟩
    let epsBar : K.K := ExtPair.conj QRatField eps
    (∀ n : Nat, QRat.eq (ExtPair.norm QRatField 30 (extPow QRatField 30 epsBar n)) QRat.one) ∧
    (∀ n : Nat, K.eq (K.mul (extPow QRatField 30 eps n) (extPow QRatField 30 epsBar n)) K.one) ∧
    (∀ n : Nat, K.Pos (extPow QRatField 30 epsBar n)) ∧
    (∀ n : Nat, K.lt (extPow QRatField 30 epsBar (n + 1)) (extPow QRatField 30 epsBar n)) ∧
    (∀ n : Nat, K.lt (extPow QRatField 30 epsBar (n + 1)) (K.ofQRat (invPow2 (n + 1)))) :=
  pell_contraction_conserves_norm (d := 30) (u := 11) (v := 2)
    (noRatSqrt_qrat noRatSqrt_30) ⟨9, rfl⟩ (nat_zero_lt_succ 1) rfl

/-- Wave-Trap leg d = 33, unit (23, 4) (23^2 = 33*4^2 + 1): exact norm-1 contraction without equilibrium. -/
theorem pell_33_contraction_conserves_norm :
    let K := QExt QRatField 33 (noRatSqrt_qrat noRatSqrt_33)
    let eps : K.K := ⟨QRat.ofNat 23, QRat.ofNat 4⟩
    let epsBar : K.K := ExtPair.conj QRatField eps
    (∀ n : Nat, QRat.eq (ExtPair.norm QRatField 33 (extPow QRatField 33 epsBar n)) QRat.one) ∧
    (∀ n : Nat, K.eq (K.mul (extPow QRatField 33 eps n) (extPow QRatField 33 epsBar n)) K.one) ∧
    (∀ n : Nat, K.Pos (extPow QRatField 33 epsBar n)) ∧
    (∀ n : Nat, K.lt (extPow QRatField 33 epsBar (n + 1)) (extPow QRatField 33 epsBar n)) ∧
    (∀ n : Nat, K.lt (extPow QRatField 33 epsBar (n + 1)) (K.ofQRat (invPow2 (n + 1)))) :=
  pell_contraction_conserves_norm (d := 33) (u := 23) (v := 4)
    (noRatSqrt_qrat noRatSqrt_33) ⟨21, rfl⟩ (nat_zero_lt_succ 3) rfl

/-- Wave-Trap cross-product d = 110, unit (21, 2) (21^2 = 110*2^2 + 1): exact norm-1 contraction without equilibrium. -/
theorem pell_110_contraction_conserves_norm :
    let K := QExt QRatField 110 (noRatSqrt_qrat noRatSqrt_110)
    let eps : K.K := ⟨QRat.ofNat 21, QRat.ofNat 2⟩
    let epsBar : K.K := ExtPair.conj QRatField eps
    (∀ n : Nat, QRat.eq (ExtPair.norm QRatField 110 (extPow QRatField 110 epsBar n)) QRat.one) ∧
    (∀ n : Nat, K.eq (K.mul (extPow QRatField 110 eps n) (extPow QRatField 110 epsBar n)) K.one) ∧
    (∀ n : Nat, K.Pos (extPow QRatField 110 epsBar n)) ∧
    (∀ n : Nat, K.lt (extPow QRatField 110 epsBar (n + 1)) (extPow QRatField 110 epsBar n)) ∧
    (∀ n : Nat, K.lt (extPow QRatField 110 epsBar (n + 1)) (K.ofQRat (invPow2 (n + 1)))) :=
  pell_contraction_conserves_norm (d := 110) (u := 21) (v := 2)
    (noRatSqrt_qrat noRatSqrt_110) ⟨19, rfl⟩ (nat_zero_lt_succ 1) rfl

/-- Benchmark d = 2, unit (3, 2) (3^2 = 2*2^2 + 1): exact norm-1 contraction without equilibrium. -/
theorem pell_2_contraction_conserves_norm :
    let K := QExt QRatField 2 (noRatSqrt_qrat noRatSqrt_2)
    let eps : K.K := ⟨QRat.ofNat 3, QRat.ofNat 2⟩
    let epsBar : K.K := ExtPair.conj QRatField eps
    (∀ n : Nat, QRat.eq (ExtPair.norm QRatField 2 (extPow QRatField 2 epsBar n)) QRat.one) ∧
    (∀ n : Nat, K.eq (K.mul (extPow QRatField 2 eps n) (extPow QRatField 2 epsBar n)) K.one) ∧
    (∀ n : Nat, K.Pos (extPow QRatField 2 epsBar n)) ∧
    (∀ n : Nat, K.lt (extPow QRatField 2 epsBar (n + 1)) (extPow QRatField 2 epsBar n)) ∧
    (∀ n : Nat, K.lt (extPow QRatField 2 epsBar (n + 1)) (K.ofQRat (invPow2 (n + 1)))) :=
  pell_contraction_conserves_norm (d := 2) (u := 3) (v := 2)
    (noRatSqrt_qrat noRatSqrt_2) ⟨1, rfl⟩ (nat_zero_lt_succ 1) rfl

/-- Master side-by-side contrast theorem (0 axioms, 0 transitive NatOps):
    Continuous-first trichotomy / IVT / LUB completeness imply LPO / LLPO / WLPO,
    while discrete `QExt QRatField 30` has decidable total order (`ltBool`), exact cut root,
    exact `1/(60*b^2)` measurement floor, and exact norm-1 inward contraction `(11 - 2*sqrt(30))^n`. -/
theorem continuum_obstruction_vs_discrete_resolution :
    let K30 := QExt QRatField 30 (noRatSqrt_qrat noRatSqrt_30)
    ((∀ x y : RegCauchy, cauchyLt x y ∨ cauchyEq x y ∨ cauchyLt y x) → LPO) ∧
    ((∀ g : RegCauchy → RegCauchy, IsTwoLipschitz g →
        cauchyLt (g cauchyNegOne) cauchyZero → cauchyLt cauchyZero (g cauchyOne) →
        ∃ r : RegCauchy, cauchyEq (g r) cauchyZero) → LLPO) ∧
    ((∀ (S : RegCauchy → Prop), (∃ x, S x) → (∃ u, ∀ x, S x → cauchyLe x u) →
        ∃ s, (∀ x, S x → cauchyLe x s) ∧ (∀ u, (∀ x, S x → cauchyLe x u) → cauchyLe s u)) → WLPO) ∧
    (∀ x y : K30.K, K30.ltBool x y = true ↔ K30.lt x y) ∧
    K30.eq (cutPoly K30 30 (ExtPair.gen QRatField)) K30.zero ∧
    (∀ r : QRat, QRat.pos r → QRatField.le r (QRat.ofNat 30) →
      K30.lt (K30.ofQRat (QRat.inv (QRat.ofNat (2 * 30 * (r.den * r.den)))))
             (K30.sub (ExtPair.gen QRatField) (K30.ofQRat r)) ∨
      K30.lt (K30.ofQRat (QRat.inv (QRat.ofNat (2 * 30 * (r.den * r.den)))))
             (K30.sub (K30.ofQRat r) (ExtPair.gen QRatField))) :=
  ⟨cauchy_trichotomy_implies_LPO,
   ivt_implies_LLPO,
   lub_completeness_implies_WLPO,
   (QExt QRatField 30 (noRatSqrt_qrat noRatSqrt_30)).ltBool_true_iff,
   qext_cut_resolved (noRatSqrt_qrat noRatSqrt_30),
   fun r hr hle => rational_measurement_gap noRatSqrt_30 r hr hle⟩

end ContinuumObstruction
