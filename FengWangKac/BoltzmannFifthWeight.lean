import FengWangKac.BoltzmannFifthPair

/-! # Independent weights in the particle Fisher identity -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Late
open JointEntropyPair Sharp Sums InformationTheory LongTime Relaxation Appendix

variable {n k m : ℕ} {i j : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {p : Pair} {σ : Direction} {V : Configuration n} {F G : Configuration n → ℝ}
variable {x y z h X Y S I : ℝ} {Z : ∀ n, ℝ → State n}
variable {μ : Measure Velocity} {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ}
variable {ξ η : Velocity} {ρ κ : ℝ} {ι : Type*}
open ParticleFI ParticleFI.Marginal
variable {P : Configuration n → Configuration n} {χ : Configuration n → ℝ}
variable {U H : Configuration n → Velocity}

structure Passive (i : Fin n) (χ : Configuration n → ℝ) : Prop where
  smooth : ContDiff ℝ 1 χ
  range : ∀ V, χ V ∈ Set.Icc (0:ℝ) 1
  fixed : ∀ V v, χ (Function.update V i v) = χ V

theorem Passive.integrable (h : Passive i χ) (hi : Integrable F) :
    Integrable (fun V => χ V * F V) :=
  hi.bdd_mul h.smooth.continuous.aestronglyMeasurable
    ⟨1,fun V => (Real.norm_of_nonneg (h.range V).1).trans_le (h.range V).2⟩

theorem Passive.divergence (h : Passive i χ) (hh : ContDiff ℝ 1 H) (V : Configuration n) :
    particleDivergence (fun x => χ x • H x) i V = χ V * particleDivergence H i V := by
  rw [particleDivergence_smul (h.smooth.differentiable le_rfl V) (hh.differentiable le_rfl V)]
  simp [particleGradient,h.fixed,gradient]

theorem Passive.weak (h : Passive i χ) (hs : HasWeakScore F P) (hh : ContDiff ℝ 1 H)
    (hk : HasCompactSupport H) :
    (∫ V, χ V * (particleDivergence H i V * F V)) =
      -(∫ V, χ V * (⟪P V i,H V⟫_ℝ * F V)) := by
  have hx : HasCompactSupport (fun x => χ x • H x) := hk.smul_left (f := χ)
  simpa only [h.divergence hh,real_inner_smul_right,mul_assoc] using
    hs.weak i (fun x => χ x • H x) (h.smooth.smul hh) hx

theorem pair_integrable (hs : HasWeakScore F P) (hh : ContDiff ℝ 1 H)
    (hk : HasCompactSupport H) (i : Fin n) :
    Integrable (fun V => ⟪P V i,H V⟫_ℝ * F V) := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hh.continuous
  have hi := hs.integrable i
  have ht : AEStronglyMeasurable (fun V => ⟪F V • P V i,H V⟫_ℝ) volume :=
    (continuous_fst.inner (𝕜 := ℝ) continuous_snd :
      Continuous (fun z : Velocity × Velocity => ⟪z.1,z.2⟫_ℝ)).comp_aestronglyMeasurable
      (hi.aestronglyMeasurable.prodMk hh.continuous.aestronglyMeasurable)
  have ha : Integrable (fun V => ⟪F V • P V i,H V⟫_ℝ) := by
    refine (hi.norm.mul_const B).mono' ht ?_
    filter_upwards with V
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
  simpa only [real_inner_smul_left,mul_comm] using ha

end Late
end FengWangKac.Boltzmann
