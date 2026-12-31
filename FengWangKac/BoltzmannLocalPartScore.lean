import FengWangKac.BoltzmannLocalPartQuadratic

/-! # A local modulus of the logarithmic gradient on collision chords -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.LocalPart
open JointEntropyPair Sharp Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal Restart Dissipative
open Finset Screen Separation
variable {q₀ : Velocity → ℝ}
variable {K₁ : Pair → ℝ}
variable {K₀ : Pair → ℝ} {e₀ : ℕ → ℝ → ℝ}
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}
variable {D₀ H : Event → ℝ} {G₀ : Pair → ℝ} {e : Event} {Y₀ : Attempt n}

/-- Only differences of logarithmic gradients at distance at most 2r are
used. A linearly growing logarithmic gradient is allowed. -/
structure Modulus (g : Velocity → ℝ) (r α K : ℝ) : Prop where
  nonneg : 0 ≤ K
  differentiable : Differentiable ℝ (logDensity g)
  variation : ∀ v w, ‖v-w‖ ≤ 2*r →
    ‖fderiv ℝ (logDensity g) v - fderiv ℝ (logDensity g) w‖ ≤ K * ‖v-w‖ ^ (α-1)

theorem Modulus.translate (he : Modulus g r α K) (v z : Velocity) :
    HasFDerivAt (fun u => logDensity g (v+u)) (fderiv ℝ (logDensity g) (v+z)) z := by
  simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using
    (he.differentiable (v+z)).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).const_add v)

theorem Modulus.difference (he : Modulus g r α K) (hv : ‖v-w‖ ≤ 2*r) (ξ : Velocity) :
    |(logDensity g (v+ξ) - logDensity g (w+ξ)) - (logDensity g v - logDensity g w)| ≤
      K * ‖v-w‖ ^ (α-1) * ‖ξ‖ := by
  let F := fun u => logDensity g (v+u) - logDensity g (w+u)
  have h (z : Velocity) : HasFDerivAt F (fderiv ℝ (logDensity g) (v+z) -
      fderiv ℝ (logDensity g) (w+z)) z := (he.translate v z).sub (he.translate w z)
  have hh (z : Velocity) : ‖fderiv ℝ F z‖ ≤ K * ‖v-w‖ ^ (α-1) := by
    rw [(h z).fderiv]
    simpa only [add_sub_add_right_eq_sub] using
      he.variation (v+z) (w+z) (by simpa only [add_sub_add_right_eq_sub] using hv)
  have hx := (convex_univ (𝕜 := ℝ) (E := Velocity)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (h z).differentiableAt) (fun z _ => hh z) (mem_univ 0) (mem_univ ξ)
  simpa only [F,add_zero,sub_zero,Real.norm_eq_abs] using hx

theorem Modulus.log_change (he : Modulus g r α K) (hg : PositiveDensity g)
    (hα : 1 ≤ α) (hp : speed p ≤ r) (σ : Direction) :
    |logIncrement g p σ| ≤ K * 2^(α-1) * speed p ^ α * arccos (cosine p σ) := by
  have hv : ‖p.1 - (p.2-shift p σ)‖ ≤ 2*speed p := by
    rw [sub_sub_eq_add_sub,add_sub_right_comm, two_mul]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (shift_le_speed p σ))
  have hv' := hv.trans (mul_le_mul_of_nonneg_left hp zero_le_two)
  have hd := he.difference hv' (shift p σ)
  rw [sub_add_cancel] at hd
  rw [logIncrement_eq hg]
  refine (le_of_eq (congrArg abs ?_)).trans (hd.trans ?_)
  · ring
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hv
    (sub_nonneg.mpr hα)) he.nonneg) (shift_le_deflection p σ) (norm_nonneg _)
    (mul_nonneg he.nonneg (Real.rpow_nonneg (mul_nonneg zero_le_two (speed_nonneg _)) _))).trans_eq ?_
  have hs : speed p ^ (α-1) * speed p = speed p ^ α := by
    by_cases hz : speed p = 0
    · rw [hz,mul_zero,Real.zero_rpow (by linarith : α ≠ 0)]
    rw [← Real.rpow_add_one hz,sub_add_cancel]
  rw [Real.mul_rpow zero_le_two (speed_nonneg _),deflection]
  dsimp
  conv_rhs => rw [← hs]
  ring

end Continuation.Fluctuation.LocalPart
end FengWangKac.Boltzmann
