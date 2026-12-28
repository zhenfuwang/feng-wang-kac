import FengWangKac.LandauCutCoercivity

/-! # Uniform frame ellipticity until first passage -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

def Elliptic (ε : ℝ) (u : ℝ → Velocity → ℝ) (τ c : ℝ) :=
  ∀ t ∈ Icc 0 τ, ∀ x S, Frame ε (u t) x S →
    ∀ p, c / bracket x^3 * ‖p‖^2 ≤ frameQuadratic S p

theorem uniform_elliptic (hB : 0 < B) (hT : 0 < T) (hK : 0 < K)
    (hd : 0 < d) (hA : 0 < A) :
    ∃ R₀ > (0:ℝ), ∃ L > (0:ℝ), ∃ c > (0:ℝ), ∀ ⦃ε R f u τ⦄, Solution ε R B T f u τ →
      ε ≤ 1 → R₀ ≤ R → (∀ x, f x ≤ K * weight 2 x) → Lower f R d A →
      TraceBound ε u τ L ∧ Elliptic ε u τ c := by
  obtain ⟨L,hL,ht⟩ := uniform_trace hB T hK
  obtain ⟨R₀,hR,c,hc,hf⟩ := uniform_floor hT hL hd hA 1
  refine ⟨R₀,hR,L,hL,ellipticity c,ellipticity_pos hc,?_⟩
  intro ε R f u τ hu he hr hk hl
  have hh := ht hu hk
  refine ⟨hh,?_⟩
  intro t hs x S hS p
  rw [hS]
  exact coercive ⟨hu.core,he⟩ (hu.data t hs) hc (hf hu hr hh hl t hs) x p

theorem Elliptic.apply (hc : Elliptic ε u τ c) (hS : Frame ε (u t) x S)
    (ht : t ∈ Icc 0 τ) (p : Velocity) :
    c*‖p‖^2 ≤ bracket x^3 * frameQuadratic S p := by
  have h := hc t ht x S hS p
  rw [div_mul_eq_mul_div,div_le_iff₀' (pow_pos (bracket_pos x) _)] at h
  exact h

end Cut

end Landau

end FengWangKac
