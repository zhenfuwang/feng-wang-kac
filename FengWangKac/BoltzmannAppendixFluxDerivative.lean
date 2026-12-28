import FengWangKac.BoltzmannAppendixFrameDivergence

/-! # The radial derivative of the frame-averaged flux -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}

theorem averaged_divergence (hΦ : RegularField Φ) (γ : ℝ) (v ξ : Velocity) (hr : 0 < r) :
    r * (∫ F, divergence Φ γ v ξ (r,F) ∂uniformFrame) =
      (γ+2) * (∫ F, flux Φ v ξ (r,F) ∂uniformFrame) +
        r * ∫ F, fluxDerivative Φ v ξ (r,F) ∂uniformFrame := by
  obtain ⟨ha,hb⟩ := flux_int hΦ v ξ hr
  have hi := ha.const_mul (γ+2)
  have hj := hb.const_mul r
  have h₁ := angular_int hΦ v ξ hr true
  have h₂ := angular_int hΦ v ξ hr false
  rw [← integral_const_mul]
  simp_rw [divergence_eq Φ γ v ξ hr]
  rw [integral_add ((hi.add'' hj).add'' h₁) h₂,integral_add (hi.add'' hj) h₁,
    integral_add hi hj,integral_const_mul,integral_const_mul,
    angular_zero hΦ v ξ hr,angular_zero hΦ v ξ hr,add_zero,add_zero]

theorem average_derivative (hΦ : RegularField Φ) (v ξ : Velocity) (hr : 0 < r) :
    HasDerivAt (fun a => ∫ F, flux Φ v ξ (a,F) ∂uniformFrame)
      (∫ F, fluxDerivative Φ v ξ (r,F) ∂uniformFrame) r := by
  have he := field_average (X := fun r F => node v (r,F)) (X' := fun _ F => radialVector F)
    (W := fun _ F => ray F) (W' := fun _ _ => 0) hΦ (Ioi_mem_nhds hr)
    (fun s hs F => node_ne v (z₀ := (s,F)) hs) (node_continuous v)
    (continuous_const.prodMk ((ray_continuous.comp continuous_snd).prodMk
      (side_continuous.comp continuous_snd))) (ray_continuous.comp continuous_snd)
    continuous_const (fun t _ F => by
      have h₁ := (hasDerivAt_id' t).smul_const (ray F)
      have h₂ := (hasDerivAt_id' t).smul_const (side F)
      rw [one_smul] at h₁ h₂
      exact (hasDerivAt_const _ _).prodMk (h₁.prodMk h₂)) (fun _ _ _ => hasDerivAt_const _ _) ξ
  simpa only [inner_zero_right,zero_mul,zero_add,flux,fluxDerivative] using he

def potentialFlux (Φ : RayField) (γ : ℝ) (v ξ : Velocity) (r : ℝ) :=
  if r = 0 then 0 else r^(γ+2) * ∫ F, flux Φ v ξ (r,F) ∂uniformFrame

theorem potential_derivative (hΦ : RegularField Φ) (γ : ℝ) (v ξ : Velocity) (hr : 0 < r) :
    HasDerivAt (potentialFlux Φ γ v ξ)
      (r^(γ+2) * ∫ F, divergence Φ γ v ξ (r,F) ∂uniformFrame) r := by
  have he := (Real.hasDerivAt_rpow_const (x := r) (p := γ+2)
    (Or.inl hr.ne')).mul (average_derivative hΦ v ξ hr)
  have hv := averaged_divergence hΦ γ v ξ hr
  have hh : r^(γ+2) = r^(γ+2-1)*r := by
    rw [← Real.rpow_add_one hr.ne',sub_add_cancel]
  refine HasDerivAt.congr_of_eventuallyEq ?_ (f := fun y =>
      y^(γ+2) * ∫ F, flux Φ v ξ (y,F) ∂uniformFrame) ?_
  · convert he using 1
    rw [hh]
    linear_combination r^(γ+2-1) * hv
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact if_neg (ne_of_gt hx)

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
