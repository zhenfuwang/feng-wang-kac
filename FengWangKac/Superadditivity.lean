import FengWangKac.RareEvent
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Superadditivity of relative entropy

We split a configuration into two blocks, each with its own strictly positive
reference density. The joint density and either of its marginals may vanish.
The marginal entropies are finite as a consequence of finite joint entropy.
The superadditive quantity here is the total entropy before division by N.
-/

noncomputable section

open MeasureTheory Real

namespace FengWangKac

variable {k r : ℕ}

/-- Total relative entropy on one particle block. -/
def totalEntropy (F G : Configuration k → ℝ) : ℝ := ∫ x, entropyDensity F G x

theorem totalEntropy_eq (hk : 0 < k) (F G : Configuration k → ℝ) :
    totalEntropy F G = k * normalizedEntropy F G := by
  rw [normalizedEntropy, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hk.ne')]
  rfl

/-- The marginal density on the first block, computed by integrating out the second. -/
def leftMarginal (J : Configuration k × Configuration r → ℝ) (x : Configuration k) : ℝ :=
  ∫ y, J (x, y)

/-- The marginal density on the second block. -/
def rightMarginal (J : Configuration k × Configuration r → ℝ) : Configuration r → ℝ :=
  leftMarginal (J ∘ Prod.swap)

/-- Entropy integrand with a product reference on the two blocks. -/
def jointEntropyDensity (J : Configuration k × Configuration r → ℝ)
    (A : Configuration k → ℝ) (B : Configuration r → ℝ)
    (z : Configuration k × Configuration r) : ℝ :=
  J z * log (J z / (A z.1 * B z.2))

/-- Two-block probability densities with finite relative entropy. -/
structure JointEntropyPair (J : Configuration k × Configuration r → ℝ)
    (A : Configuration k → ℝ) (B : Configuration r → ℝ) : Prop where
  nonneg : ∀ᵐ z ∂volume, 0 ≤ J z
  mass : (∫ z, J z) = 1
  left_pos : ∀ x, 0 < A x
  right_pos : ∀ y, 0 < B y
  left_mass : (∫ x, A x) = 1
  right_mass : (∫ y, B y) = 1
  integrable : Integrable (jointEntropyDensity J A B)

private theorem supporting_line {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (ha : 0 < a) :
    x * log a + x - a * y ≤ x * log (x / y) := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using (mul_pos ha hy).le
  have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos (mul_pos ha hy) hx)) hx.le
  rw [log_div (mul_pos ha hy).ne' hx.ne', log_mul ha.ne' hy.ne',
    sub_mul (a * y / x), div_mul_cancel₀ _ hx.ne'] at h
  rw [log_div hx.ne' hy.ne']
  linarith

/-- Gibbs' inequality also applies to an empty residual block. -/
theorem EntropyPair.totalEntropy_nonneg {F G : Configuration k → ℝ}
    (h : EntropyPair F G) : 0 ≤ totalEntropy F G := by
  have hlo : F - G ≤ᵐ[volume] entropyDensity F G := by
    filter_upwards [h.nonneg, h.pos] with x hx hy
    simpa only [log_one, mul_zero, zero_add, one_mul] using supporting_line hx hy zero_lt_one
  have hi := integral_mono_ae (h.integrable_left.sub h.integrable_right) h.integrable hlo
  rw [integral_sub' h.integrable_left h.integrable_right, h.mass, h.reference_mass, sub_self] at hi
  exact hi

namespace JointEntropyPair

variable {J : Configuration k × Configuration r → ℝ}
variable {A : Configuration k → ℝ} {B : Configuration r → ℝ}

theorem integrable_joint (h : JointEntropyPair J A B) : Integrable J :=
  Integrable.of_integral_ne_zero (h.mass.trans_ne one_ne_zero)

theorem swap (h : JointEntropyPair J A B) : JointEntropyPair (J ∘ Prod.swap) B A := by
  refine ⟨Measure.measurePreserving_swap.quasiMeasurePreserving.ae h.nonneg,
    (integral_prod_swap J).trans h.mass, h.right_pos, h.left_pos,
    h.right_mass, h.left_mass, ?_⟩
  have e : jointEntropyDensity (J ∘ Prod.swap) B A =
      fun z => jointEntropyDensity J A B z.swap := by
    funext z
    simp only [jointEntropyDensity, Function.comp_apply, Prod.fst_swap, Prod.snd_swap,
      mul_comm (B z.1)]
  rw [e]
  exact h.integrable.swap

/-- Jensen's inequality on the fibers, including the fibers of mass zero. -/
theorem left_pair (h : JointEntropyPair J A B) : EntropyPair (leftMarginal J) A := by
  have iJ := h.integrable_joint
  have iA := Integrable.of_integral_ne_zero (h.left_mass.trans_ne one_ne_zero)
  have iB := Integrable.of_integral_ne_zero (h.right_mass.trans_ne one_ne_zero)
  have iL : Integrable (leftMarginal J) := iJ.integral_prod_left
  have hnn : ∀ᵐ x ∂volume, ∀ᵐ y ∂volume, 0 ≤ J (x, y) := Measure.ae_ae_of_ae_prod h.nonneg
  have hL : ∀ᵐ x ∂volume, 0 ≤ leftMarginal J x :=
    hnn.mono fun _ hx => integral_nonneg_of_ae hx
  refine ⟨hL, ae_of_all _ h.left_pos, (integral_prod J iJ).symm.trans h.mass,
    h.left_mass, ?_⟩
  have hlo : leftMarginal J - A ≤ᵐ[volume] entropyDensity (leftMarginal J) A := by
    filter_upwards [hL] with x hx
    simpa only [log_one, mul_zero, zero_add, one_mul] using
      supporting_line hx (h.left_pos x) zero_lt_one
  have hu : entropyDensity (leftMarginal J) A ≤ᵐ[volume]
      fun x => ∫ y, jointEntropyDensity J A B (x, y) := by
    filter_upwards [hL, hnn, iJ.prod_right_ae, h.integrable.prod_right_ae] with x hx hj ij ih
    rcases hx.eq_or_lt with hz | hp
    · have hzero := (integral_eq_zero_iff_of_nonneg_ae hj ij).mp hz.symm
      have he : (fun y => jointEntropyDensity J A B (x, y)) =ᵐ[volume] 0 := by
        filter_upwards [hzero] with y hy
        simp [jointEntropyDensity, hy]
      simp [integral_congr_ae he, entropyDensity, ← hz]
    let a := leftMarginal J x / A x
    have ha : 0 < a := div_pos hp (h.left_pos x)
    have hbound : (fun y => J (x, y) * log a + J (x, y) - (a * A x) * B y) ≤ᵐ[volume]
        fun y => jointEntropyDensity J A B (x, y) := by
      filter_upwards [hj] with y hy
      rw [mul_assoc a]
      exact supporting_line hy (mul_pos (h.left_pos x) (h.right_pos y)) ha
    have hle := integral_mono_ae (((ij.mul_const (log a)).add ij).sub
      (iB.const_mul (a * A x))) ih hbound
    rw [integral_sub' ((ij.mul_const (log a)).add ij) (iB.const_mul (a * A x)),
      integral_add' (ij.mul_const (log a)) ij, integral_mul_const, integral_const_mul,
      h.right_mass, mul_one, show a * A x = leftMarginal J x from
        div_mul_cancel₀ _ (h.left_pos x).ne'] at hle
    unfold leftMarginal at hle
    rwa [add_sub_cancel_right] at hle
  have hmeas : AEStronglyMeasurable (entropyDensity (leftMarginal J) A) volume :=
    (iL.aemeasurable.mul (iL.aemeasurable.div iA.aemeasurable).log).aestronglyMeasurable
  exact integrable_of_le_of_le hmeas hlo hu (iL.sub iA) h.integrable.integral_prod_left

theorem right_pair (h : JointEntropyPair J A B) : EntropyPair (rightMarginal J) B :=
  h.swap.left_pair

/-- Pulling an integrable test back along the first projection is legitimate
even for an unbounded log-likelihood ratio. -/
theorem integral_left_test (h : JointEntropyPair J A B) {φ : Configuration k → ℝ}
    (hm : AEMeasurable φ volume) (hi : Integrable (fun x => leftMarginal J x * φ x)) :
    Integrable (fun z => J z * φ z.1) ∧
      (∫ z, J z * φ z.1) = ∫ x, leftMarginal J x * φ x := by
  have iJ := h.integrable_joint
  have hnn : ∀ᵐ x ∂volume, ∀ᵐ y ∂volume, 0 ≤ J (x, y) := Measure.ae_ae_of_ae_prod h.nonneg
  have iU : Integrable (fun z => J z * φ z.1) := by
    apply (integrable_prod_iff (iJ.aemeasurable.mul hm.comp_fst).aestronglyMeasurable).mpr
    refine ⟨iJ.prod_right_ae.mono fun x hx => hx.mul_const (φ x), hi.norm.congr ?_⟩
    filter_upwards [hnn] with x hx
    have hL : 0 ≤ leftMarginal J x := integral_nonneg_of_ae hx
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hL, leftMarginal, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [hx] with y hy
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hy]
  refine ⟨iU, ?_⟩
  refine (integral_prod _ iU).trans ?_
  simp only [integral_mul_const, leftMarginal]

/-- On fibers where the marginal vanishes the joint density vanishes almost everywhere. -/
theorem left_support (h : JointEntropyPair J A B) :
    ∀ᵐ z ∂volume, J z ≠ 0 → 0 < leftMarginal J z.1 := by
  let M := leftMarginal J
  let φ (x : Configuration k) := 1 - M x / M x
  have hm : AEMeasurable M volume := h.left_pair.integrable_left.aemeasurable
  have hφ : AEMeasurable φ volume := aemeasurable_const.sub (hm.div hm)
  have he : (fun x => M x * φ x) = 0 := by
    funext x
    by_cases hx : M x = 0 <;> simp [φ, hx]
  obtain ⟨hi, hq⟩ := h.integral_left_test hφ (show Integrable (fun x => M x * φ x) by
    rw [he]; exact integrable_zero _ _ _)
  change (∫ z, J z * φ z.1) = ∫ x, M x * φ x at hq
  rw [he] at hq
  change (∫ z, J z * φ z.1) = ∫ _ : Configuration k, (0 : ℝ) at hq
  rw [integral_zero] at hq
  have hz : (fun z => J z * φ z.1) =ᵐ[volume] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ hi).mp hq
    filter_upwards [h.nonneg] with z hz
    by_cases hx : M z.1 = 0 <;> simp [φ, hx, hz]
  have hL : ∀ᵐ z : Configuration k × Configuration r ∂volume, 0 ≤ M z.1 :=
    Measure.quasiMeasurePreserving_fst.ae h.left_pair.nonneg
  filter_upwards [hz, hL] with z hz hl
  intro hj
  refine hl.lt_of_ne ?_
  intro hx
  exact hj (by simpa [φ, ← hx] using hz)

private theorem two_block_lower {x a b m n : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (h₁ : x ≠ 0 → 0 < m) (h₂ : x ≠ 0 → 0 < n) :
    x * log (m / a) + x * log (n / b) + x - m * n ≤ x * log (x / (a * b)) := by
  by_cases hz : x = 0
  · simpa [hz] using mul_nonneg hm hn
  have hm' := div_pos (h₁ hz) ha
  have hn' := div_pos (h₂ hz) hb
  have h := supporting_line hx (mul_pos ha hb) (mul_pos hm' hn')
  rw [log_mul hm'.ne' hn'.ne', mul_add, mul_mul_mul_comm (m / a) (n / b) a b,
    div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hb.ne'] at h
  exact h

/-- Superadditivity of total entropy against a product reference. -/
theorem superadditivity (h : JointEntropyPair J A B) :
    totalEntropy (leftMarginal J) A + totalEntropy (rightMarginal J) B ≤
      ∫ z, jointEntropyDensity J A B z := by
  let L := leftMarginal J
  let R := rightMarginal J
  let u (z : Configuration k × Configuration r) := J z * log (L z.1 / A z.1)
  let v (z : Configuration k × Configuration r) := J z * log (R z.2 / B z.2)
  have hL := h.left_pair
  have hR := h.right_pair
  obtain ⟨iu, hu⟩ := h.integral_left_test
    (hL.integrable_left.aemeasurable.div hL.integrable_right.aemeasurable).log hL.integrable
  obtain ⟨iv', hv'⟩ := h.swap.integral_left_test
    (hR.integrable_left.aemeasurable.div hR.integrable_right.aemeasurable).log hR.integrable
  have iv : Integrable v := iv'.swap
  have hv : (∫ z, v z) = totalEntropy R B := (integral_prod_swap _).symm.trans hv'
  have iLR := hL.integrable_left.mul_prod hR.integrable_left
  have hnnL : ∀ᵐ z : Configuration k × Configuration r ∂volume, 0 ≤ L z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hL.nonneg
  have hnnR : ∀ᵐ z : Configuration k × Configuration r ∂volume, 0 ≤ R z.2 :=
    Measure.quasiMeasurePreserving_snd.ae hR.nonneg
  have hs : ∀ᵐ z ∂volume, J z ≠ 0 → 0 < R z.2 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae h.swap.left_support
  have hle : u + v + J - (fun z => L z.1 * R z.2) ≤ᵐ[volume] jointEntropyDensity J A B := by
    filter_upwards [h.nonneg, hnnL, hnnR, h.left_support, hs] with z hz h₁ h₂ h₃ h₄
    exact two_block_lower hz (h.left_pos z.1) (h.right_pos z.2) h₁ h₂ h₃ h₄
  have iJ := h.integrable_joint
  have hbound := integral_mono_ae (((iu.add iv).add iJ).sub iLR) h.integrable hle
  have mLR : (∫ z : Configuration k × Configuration r, L z.1 * R z.2) = 1 :=
    (integral_prod_mul L R).trans (by unfold L R; rw [hL.mass, hR.mass, one_mul])
  rw [integral_sub' ((iu.add iv).add iJ) iLR, integral_add' (iu.add iv) iJ,
    integral_add' iu iv, hu, hv, h.mass, mLR, add_sub_cancel_right] at hbound
  exact hbound

end JointEntropyPair
end FengWangKac
