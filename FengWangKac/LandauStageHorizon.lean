import FengWangKac.LandauStageCeiling

/-! # Exclusion of early stopping without an a priori continuation hypothesis -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V S : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {σ₀ : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Stage
open Cut
variable {Z : Extraction a B T f}

theorem no_early_stop (a : InitialBounds) (f : Velocity → ℝ) (ht : 0 < T) :
    ∃ B > a.L₀, ∀ Z : Extraction a B T f, Z.τ = T := by
  obtain ⟨A,_,hA⟩ := half_ceiling a f ht
  let B := max (max 1 a.L₀) A + 1
  have hB : 1 ≤ B :=
    ((le_max_left 1 a.L₀).trans (le_max_left _ _)).trans (le_add_of_nonneg_right zero_le_one)
  have h₀ : a.L₀ < B := ((le_max_right 1 a.L₀).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  have h₁ : A < B := (le_max_right _ _).trans_lt (lt_add_one _)
  refine ⟨B,h₀,fun Z => Z.horizon.2.eq_or_lt.resolve_right ?_⟩
  intro he
  obtain ⟨x,_,hx⟩ := Z.hit he
  have hc : Continuous (fun r => Z.u r x) :=
    Z.continuous.comp (continuous_id.prodMk continuous_const)
  have hh : Z.u Z.τ x ≤ B/2 := by
    refine le_of_tendsto (hc.continuousWithinAt (s := Iio Z.τ) (x := Z.τ)).tendsto ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds Z.positive)]
      with s hs hs'
    obtain ⟨W⟩ := restrict Z hs' hs
    rw [← W.agree s le_rfl]
    exact le_of_not_ge fun h => h₁.not_ge (hA W hB s ⟨hs'.le,le_rfl⟩ x h)
  linarith only [hh,hx,hB]

end Stage

end Landau

end FengWangKac
