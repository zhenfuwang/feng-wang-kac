import FengWangKac.BoltzmannEnergyRate

/-! # Frequencies of hard potentials on invariant energy sublevels -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {W W' : Rate} {K D L R γ : ℝ} {b : Angular} {p : Pair} {σ : Direction}

theorem hard_eq (b : Angular) (hγ : 0 < γ) (p : Pair) (σ : Direction) :
    full b γ (p,σ) = speed p ^ γ * b (dot (incoming p) σ) := by
  by_cases hp : speed p = 0
  · simp [full,isotropic,hp,Real.zero_rpow hγ.ne']
  exact full_eq hp b γ σ

theorem hard_integrable (hb : b.Cutoff) (hγ : 0 < γ) (p : Pair) :
    Integrable (fun σ => full b γ (p,σ)) surface := by
  simp_rw [hard_eq b hγ]
  exact (hb.integrable _).const_mul _

theorem hard_frequency (b : Angular) (hγ : 0 < γ) (p : Pair) :
    (full b γ).pair.frequency p = speed p ^ γ * b.mass := by
  change (∫ σ, full b γ (p,σ) ∂surface) = _
  simp_rw [hard_eq b hγ]
  rw [integral_const_mul,b.integral]

def hardBound (b : Angular) (γ K : ℝ) := (√(2*K))^γ * b.mass

theorem hard_bounded (hb : b.Cutoff) (hγ : 0 < γ) (K : ℝ) :
    ((full b γ).below K).pair.Bounded (hardBound b γ K) := by
  have h₁ (p : Pair) (h : energy p ≤ K) (σ : Direction) :
      (full b γ).below K (p,σ) = full b γ (p,σ) := if_pos h
  have h₂ (p : Pair) (h : ¬ energy p ≤ K) (σ : Direction) :
      (full b γ).below K (p,σ) = 0 := if_neg h
  have hB : 0 ≤ hardBound b γ K := mul_nonneg (Real.rpow_nonneg (sqrt_nonneg _) _) hb.mass_pos.le
  refine ⟨hB,?_,?_⟩
  · intro p
    change Integrable (fun σ => (full b γ).below K (p,σ)) surface
    by_cases hp : energy p ≤ K
    · simp_rw [h₁ p hp]
      exact hard_integrable hb hγ p
    simp [h₂ p hp]
  intro p
  change (∫ σ, (full b γ).below K (p,σ) ∂surface) ≤ _
  by_cases hp : energy p ≤ K
  · simp_rw [h₁ p hp]
    refine (hard_frequency b hγ p).trans_le (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (speed_nonneg p) ?_ hγ.le) hb.mass_pos.le)
    apply (Real.le_sqrt (speed_nonneg p) (by linarith [energy_nonneg p])).mpr
    exact (speed_sq p).trans (by linarith)
  simpa only [h₂ p hp,integral_zero] using hB

theorem hardBound_radius (b : Angular) (γ : ℝ) (hR : 0 ≤ R) :
    hardBound b γ (2*R^2) = (2^γ * b.mass) * R^γ := by
  rw [hardBound,show 2*(2*R^2) = (2*R)^2 by ring,sqrt_sq (by positivity),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hR]
  ring

end FengWangKac.Boltzmann
