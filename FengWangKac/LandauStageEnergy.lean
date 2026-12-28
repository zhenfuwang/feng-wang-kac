import FengWangKac.LandauStageStart

/-! # Uniform Hessian energy dynamics along the approximating family -/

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

theorem evolution (Z : Extraction a B T f) :
    ∃ K > 0, ∃ L > 0, ∀ᶠ n in atTop,
      Evolves 8 K L 0 (Z.family.stop n) (fun t => orderedSquare 2 (Z.family.flow n t)) := by
  have hd := Z.family.density
  obtain ⟨A,hA,h₀⟩ := initial_decay hd 3
  have := a.gradient_pos
  obtain ⟨R,_,L,hL,c,hc,C,hC,hg⟩ := uniform_geometry Z.family.size_pos Z.family.time hA
    (lowerMass_pos a) (by positivity : 0 < 4*a.L₁)
  obtain ⟨K,hK,hk⟩ := global_dissipation 1 (by decide : 3 ≤ 4) Z.uniform.size hc hC
  refine ⟨K,hK,L,hL,?_⟩
  filter_upwards [Z.family.grows.eventually (eventually_ge_atTop R)] with n hn
  have hu := Z.family.solves n
  have he := hg hu (SmoothProfile.radius_le _) hn
    (fun x => (le_abs_self _).trans (h₀ _ [] (by decide) x)) (initial_lower hd _)
  intro t ht y _
  have h := Ioc_subset_Icc_self ht
  obtain ⟨S,hS⟩ := frame_exists hu.core (hu.data _ h) y
  have hh := hk hu.core he.large (hu.data _ h) hS (he.elliptic _ h y S hS)
    (he.first t h) ((Z.uniform.decay n _ h).weaken (by decide) le_rfl)
  exact ⟨_,hu.square_time h 2 y,hh.growth (he.trace t h y S hS) (bernsteinCutoff_range _ _)⟩

theorem energy_bound (Z : Extraction a B T f) (n : ℕ) (t : ℝ)
    (ht : t ∈ Icc 0 (Z.family.stop n)) (v : Velocity) :
    orderedSquare 2 (Z.family.flow n t) v ≤ 3^2*Z.K^2 :=
  (square_bound (n := 2) (fun I hi => Z.uniform.decay n t ht I hi.le v)).trans
    (mul_le_of_le_one_right (by positivity) (weight_one _ _))

theorem energy_limit (Z : Extraction a B T f) (ht : t ∈ Ioc 0 Z.τ) (x : Velocity) :
    Tendsto (fun n => orderedSquare 2 (Z.family.frozen n t) x) atTop
      (𝓝 (orderedSquare 2 (Z.u t) x)) :=
  tendsto_finset_sum _ fun I _ => (Z.word_limit ht (List.ofFn I) x).pow 2

end Stage

end Landau

end FengWangKac
