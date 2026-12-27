import FengWangKac.BoltzmannJump
import FengWangKac.BoltzmannCutoff

/-! # The angular moment bounds all truncated jump frequencies -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}
variable {W : Rate} {F : Configuration n → ℝ} {f : Velocity → ℝ}

variable {g φ : Velocity → ℝ} {L C : ℝ}

variable {b : Angular} {γ ε δ c : ℝ}

def gap (ε : ℝ) := 1 - cos ε ^ 2

theorem gap_pos (hε : 0 < ε) (he : ε ≤ π/2) : 0 < gap ε := by
  have hn : 0 ≤ cos ε := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],he⟩
  have ht : cos ε < 1 := by
    simpa only [cos_zero] using
      cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl (0:ℝ)) he hε
  exact sub_pos.mpr (by simpa only [one_pow] using pow_lt_pow_left₀ ht hn (by decide : 2 ≠ 0))

def frequencyBound (b : Angular) (γ ε : ℝ) := ε ^ γ / gap ε * b.betaTwo

theorem cutoff_bound (hb : b.Folded) (hγ : γ ≤ 0) (hε : 0 < ε) (he : ε ≤ π/2)
    (p : Pair) (σ : Direction) :
    cutoff b γ ε (p,σ) ≤ ε ^ γ / gap ε * secondWeight b (dot (incoming p) σ) := by
  have hg := gap_pos hε he
  have hw := b.second_nonneg (incoming p) σ
  rw [cutoff_eq]
  by_cases hz : speed p = 0
  · have hf : full b γ (p,σ) = 0 := by simp [full,isotropic,hz]
    rw [hf,ite_self]
    exact mul_nonneg (by positivity) hw
  rw [full_eq hz]
  split
  · next h =>
      have hr : speed p ^ γ ≤ ε ^ γ := by
        rcases h.2 with h|h
        · rw [le_antisymm hγ h,rpow_zero,rpow_zero]
        exact rpow_le_rpow_of_nonpos hε h hγ
      change speed p ^ γ * b (cosine p σ) ≤ ε ^ γ / gap ε * ((1 - cosine p σ ^ 2) * b (cosine p σ))
      by_cases hc : b (cosine p σ) = 0
      · simp [hc]
      have hq : gap ε ≤ 1 - cosine p σ ^ 2 :=
        sub_le_sub_left (pow_le_pow_left₀ (hb _ hc).1 h.1 2) _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hr.trans
        ((div_mul_cancel₀ (ε ^ γ) hg.ne').symm.le.trans
          (mul_le_mul_of_nonneg_left hq (by positivity)))) (b.nonneg _)
  exact mul_nonneg (by positivity) hw

theorem cutoff_frequency (hb : b.Folded) (hγ : γ ≤ 0) (hε : 0 < ε) (he : ε ≤ π/2) :
    (cutoff b γ ε).pair.Bounded (frequencyBound b γ ε) := by
  have hg := gap_pos hε he
  have hi (p : Pair) : Integrable (fun σ => cutoff b γ ε (p,σ)) surface := by
    refine ((b.second_integrable (incoming p)).const_mul (ε ^ γ / gap ε)).mono'
      ((cutoff b γ ε).measurable.comp measurable_prodMk_left).aestronglyMeasurable ?_
    filter_upwards with σ
    rw [Real.norm_of_nonneg ((cutoff b γ ε).nonneg _)]
    exact cutoff_bound hb hγ hε he p σ
  refine ⟨mul_nonneg (by positivity) b.second_pos.le,hi,fun p => ?_⟩
  have hu := integral_mono (hi p) ((b.second_integrable (incoming p)).const_mul (ε ^ γ / gap ε))
    (cutoff_bound hb hγ hε he p)
  rw [integral_const_mul,b.second_integral] at hu
  exact hu

theorem maxwell_frequency (hb : b.Cutoff) : (full b 0).pair.Bounded b.mass := by
  have he (p : Pair) (h : speed p ≠ 0) (σ : Direction) :
      full b 0 (p,σ) = b (dot (incoming p) σ) := by rw [full_eq h,rpow_zero,one_mul]; rfl
  have hz (p : Pair) (h : speed p = 0) (σ : Direction) : full b 0 (p,σ) = 0 := by
    simp [full,isotropic,h]
  refine ⟨hb.mass_pos.le,?_,?_⟩
  · intro p
    change Integrable (fun σ => full b 0 (p,σ)) surface
    by_cases h : speed p = 0
    · simp [hz p h]
    simp_rw [he p h]
    exact hb.integrable _
  intro p
  change (∫ σ, full b 0 (p,σ) ∂surface) ≤ b.mass
  by_cases h : speed p = 0
  · simpa only [hz p h,integral_zero] using hb.mass_pos.le
  simp_rw [he p h]
  exact (b.integral _).le

end FengWangKac.Boltzmann
