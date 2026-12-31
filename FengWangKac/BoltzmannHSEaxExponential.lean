import FengWangKac.BoltzmannHSEaxPower

/-! # Suppression by the time attenuation on expanded windows -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}

theorem negative_large (hδ : 0 < δ) :
    Tendsto (fun r : ℝ => r^(-δ)) (𝓝[>] 0) atTop := by
  have h₀ : Tendsto (fun r : ℝ => r^δ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨small_rpow hδ,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact Real.rpow_pos_of_pos (mem_Ioi.mp hr) _
  refine (tendsto_inv_nhdsGT_zero.comp h₀).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (Real.rpow_neg (mem_Ioi.mp hr).le _).symm

theorem exponential_small (hδ : 0 < δ) (hC : 0 < C) (α : ℝ) :
    LowerOrder (fun r => exp (-(C*r^(-δ)))) α := by
  intro ε hε
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (α/δ) C hC).comp
    (negative_large hδ)
  filter_upwards [he.eventually (ge_mem_nhds hε),self_mem_nhdsWithin] with r hr hr'
  have hp := mem_Ioi.mp hr'
  change (r^(-δ))^(α/δ)*exp (-C*r^(-δ)) ≤ ε at hr
  rw [← Real.rpow_mul hp.le,show -δ*(α/δ) = -α by field_simp,
    Real.rpow_neg hp.le,neg_mul,inv_mul_le_iff₀ (by positivity),mul_comm _ ε] at hr
  exact hr

theorem Setup.suppression (H₀ : Setup u ν₀ X t) (h : δ*ν₀ < ξ) (α : ℝ) :
    LowerOrder (fun r => exp (-(H₀.drag (r^(-δ)) * r^(-ξ)))) α := by
  have hh := exponential_small (sub_pos.mpr h)
    (mul_pos H₀.reserve (strength_pos H₀.angles.lower_pos ν₀)) α
  intro ε hε
  filter_upwards [hh ε hε,self_mem_nhdsWithin] with r hr hr'
  have hp := mem_Ioi.mp hr'
  simp only [drag,damping,← Real.rpow_mul hp.le,neg_mul_neg]
  rw [show H₀.κ*r^(δ*ν₀)*strength H₀.l ν₀*r^(-ξ) =
    H₀.κ*strength H₀.l ν₀*(r^(δ*ν₀)*r^(-ξ)) by ring,← Real.rpow_add hp,
    show δ*ν₀ + -ξ = -(ξ-δ*ν₀) by ring]
  exact hr

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
