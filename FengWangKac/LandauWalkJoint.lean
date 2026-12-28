import FengWangKac.LandauWalkJetLimit

/-! # Joint continuity from continuity of the density and spatial control -/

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
namespace Walk

variable {W : Field} {F G : Params → ℝ} {θ : Params}
variable {μ : Measure Velocity} {g₀ g₁ : Velocity → Velocity → ℝ}
variable {𝓜 : Model R}
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {Z : Limit 𝓜 B T f}

theorem joint_of_controlled {S : Set ℝ}
    (hu : ContinuousOn (Function.uncurry u) (S ×ˢ univ))
    (hc : ∀ s : ℕ → ℝ, (∀ n, s n ∈ S) → ∀ t ∈ S, Tendsto s atTop (𝓝 t) →
      Controlled (fun n => u (s n))) (I : Word) :
    ContinuousOn (fun z : ℝ × Velocity => partialD I (u z.1) z.2) (S ×ˢ univ) := by
  rw [continuousOn_iff_continuous_restrict]
  refine continuous_iff_continuousAt.mpr fun z => tendsto_iff_seq_tendsto.mpr ?_
  intro y hy
  have he : Tendsto (fun n => (y n).val) atTop (𝓝 z.val) :=
    (continuous_subtype_val.tendsto z).comp hy
  have ht : Tendsto (fun n => (y n).val.1) atTop (𝓝 z.val.1) :=
    (continuous_fst.tendsto _).comp he
  have hx : Tendsto (fun n => (y n).val.2) atTop (𝓝 z.val.2) :=
    (continuous_snd.tendsto _).comp he
  have hs (n) := (y n).property.1
  have hm (v : Velocity) :
      Tendsto (fun n => u (y n).val.1 v) atTop (𝓝 (u z.val.1 v)) := by
    have hv : Tendsto (fun n => ((y n).val.1,v)) atTop (𝓝[S ×ˢ univ] (z.val.1,v)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht.prodMk_nhds tendsto_const_nhds,
        Eventually.of_forall fun n => ⟨hs n,mem_univ _⟩⟩
    exact (hu (z.val.1,v) ⟨z.property.1,mem_univ _⟩).tendsto.comp hv
  exact (hc _ hs _ z.property.1 ht).moving hm I hx

theorem Limit.joint (Z : Limit 𝓜 B T f) (I : Word) :
    ContinuousOn (fun z : ℝ × Velocity => partialD I (Z.u z.1) z.2) (Icc 0 T ×ˢ univ) := by
  refine joint_of_controlled Z.continuous ?_ I
  intro s hs _ _ _
  refine ⟨fun n => Z.regular (hs n),?_⟩
  intro k _
  obtain ⟨K,hK,hk⟩ := Z.bounds k
  exact ⟨K,hK,Eventually.of_forall fun n J hj y _ => hk _ (hs n) J hj y⟩

end Walk

end Landau

end FengWangKac
