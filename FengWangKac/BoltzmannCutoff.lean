import FengWangKac.BoltzmannAngular

/-! # Power-law collision rates and the angular and relative velocity cutoffs -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}
variable {W : Rate} {F : Configuration n → ℝ} {f : Velocity → ℝ}

variable {g φ : Velocity → ℝ} {L C : ℝ}

variable {b : Angular} {γ ε δ c : ℝ}

def fullKernel (b : Angular) (γ : ℝ) (z : ℝ × ℝ) := |z.1| ^ γ * b z.2

def kernel (b : Angular) (γ ε : ℝ) (z : ℝ × ℝ) :=
  if z.2 ≤ cos ε ∧ (0 ≤ γ ∨ ε ≤ z.1) then fullKernel b γ z else 0

theorem full_meas (b : Angular) (γ : ℝ) : Measurable (fullKernel b γ) :=
  by
    unfold fullKernel
    simp_rw [← Real.norm_eq_abs]
    exact (measurable_fst.norm.pow_const γ).mul (b.measurable.comp measurable_snd)

theorem full_nonneg (b : Angular) (γ : ℝ) (z) : 0 ≤ fullKernel b γ z :=
  mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (b.nonneg _)

theorem kernel_meas (b : Angular) (γ ε : ℝ) : Measurable (kernel b γ ε) := by
  have hg : MeasurableSet {z : ℝ × ℝ | 0 ≤ γ} := MeasurableSet.const _
  exact Measurable.ite ((measurableSet_le measurable_snd measurable_const).inter
    (hg.union (measurableSet_le measurable_const measurable_fst))) (full_meas _ _) measurable_const

theorem kernel_nonneg (b : Angular) (γ ε : ℝ) (z) : 0 ≤ kernel b γ ε z := by
  unfold kernel
  split
  · exact full_nonneg _ _ _
  exact le_rfl

def full (b : Angular) (γ : ℝ) : Rate :=
  isotropic (fullKernel b γ) (full_meas _ _) (full_nonneg _ _)

def cutoff (b : Angular) (γ ε : ℝ) : Rate :=
  isotropic (kernel b γ ε) (kernel_meas _ _ _) (kernel_nonneg _ _ _)

theorem full_eq (h : speed p ≠ 0) (b : Angular) (γ : ℝ) (σ : Direction) :
    full b γ (p,σ) = speed p ^ γ * b (cosine p σ) := by
  simp only [full,isotropic,h,if_false,fullKernel,abs_of_nonneg (speed_nonneg _)]

theorem cutoff_eq (b : Angular) (γ ε : ℝ) (x : Event) :
    cutoff b γ ε x =
      if cosine x.1 x.2 ≤ cos ε ∧ (0 ≤ γ ∨ ε ≤ speed x.1) then full b γ x else 0 := by
  by_cases h : speed x.1 = 0 <;> simp [full,cutoff,isotropic,kernel,h]

theorem cutoff_le (b : Angular) (γ ε : ℝ) (x : Event) :
    cutoff b γ ε x ≤ full b γ x := by
  rw [cutoff_eq]
  split
  · exact le_rfl
  exact (full b γ).nonneg _

theorem cutoff_mono (b : Angular) (γ : ℝ) (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hε : ε ≤ π)
    (x : Event) : cutoff b γ ε x ≤ cutoff b γ δ x := by
  rw [cutoff_eq]
  split
  · next h =>
      rw [cutoff_eq,if_pos ⟨h.1.trans (cos_le_cos_of_nonneg_of_le_pi hδ hε hδε),
        h.2.imp_right (hδε.trans ·)⟩]
  exact (cutoff b γ δ).nonneg _

theorem eventually_full (hb : b.Folded) (γ : ℝ) (x : Event) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), cutoff b γ ε x = full b γ x := by
  by_cases hz : full b γ x = 0
  · exact Eventually.of_forall fun ε => le_antisymm (cutoff_le _ _ _ _) (by
      rw [hz]; exact (cutoff b γ ε).nonneg _)
  rcases x with ⟨p,σ⟩
  have hp : speed p ≠ 0 := by intro h; simp [full,isotropic,h] at hz
  rw [full_eq hp] at hz
  have hc := (hb _ (right_ne_zero_of_mul hz)).2
  have hl : Tendsto cos (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa only [cos_zero] using (continuous_cos.continuousWithinAt (x := (0:ℝ)) (s := Ioi 0)).tendsto
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < speed p :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ((speed_nonneg _).lt_of_ne hp.symm))
  filter_upwards [hl.eventually (lt_mem_nhds hc),hh] with ε h h'
  rw [cutoff_eq,if_pos ⟨h.le,Or.inr h'.le⟩]

end FengWangKac.Boltzmann
