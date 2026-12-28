import FengWangKac.LandauBootstrapCoulomb

/-! # Joint continuity of Coulomb averages for spatially regular families -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Bootstrap

open Cut
variable {U : Set ℝ} {F : ℝ → Velocity → ℝ}

theorem Layer.bounded (h : Layer 2 U u) :
    ∃ K > (0:ℝ), ∀ t ∈ U, Bounded (u t) K := by
  obtain ⟨K,hK,hk⟩ := h.bounds 0
  exact ⟨K,hK,fun t ht => (hk t ht).bounded le_rfl⟩

theorem Layer.joint (h : Layer 2 U u) (p q : Velocity) :
    ContinuousOn (fun z : ℝ × Velocity => potential p q (u z.1) z.2) (U ×ˢ univ) := by
  obtain ⟨K,hK,hk⟩ := h.bounded
  rintro ⟨t,x⟩ ht
  have he : ∀ᶠ z in 𝓝[U ×ˢ (univ : Set Velocity)] (t,x), z.1 ∈ U ∧ z.2 ∈ closedBall x 1 := by
    have hh : Tendsto Prod.snd (𝓝[U ×ˢ (univ : Set Velocity)] (t,x)) (𝓝 x) :=
      continuous_snd.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin,hh.eventually (eventually_mem_set.mpr
      (closedBall_mem_nhds x zero_lt_one))] with z hz hz'
    exact ⟨hz.1,hz'⟩
  have hb (z : ℝ × Velocity) (hz : z.1 ∈ U ∧ z.2 ∈ closedBall x 1) :=
    shifted_bound (hk z.1 hz.1) hz.2
  simp_rw [potential_shift p q x]
  refine continuousWithinAt_of_dominated
    (F := fun (z : ℝ × Velocity) w => ⟪p,coulomb (x-w) q⟫_ℝ * u z.1 (w+(z.2-x)))
    (he.mono fun z hz => ((hb z hz).bilinear_int
      ((h.spatial.regular _ hz.1).continuous.comp (continuous_id.add continuous_const)) x p q).1)
    (he.mono fun z hz => (hb z hz).kernel x p q) ((envelope_int x).const_mul _) ?_
  refine ae_of_all _ fun w => continuousWithinAt_const.mul ?_
  exact (h.spatial.continuous.comp (f := fun z : ℝ × Velocity => (z.1,w+(z.2-x)))
    (by fun_prop) (fun _ hz => ⟨hz.1,mem_univ _⟩)) _ ht

end Bootstrap

end Landau

end FengWangKac
