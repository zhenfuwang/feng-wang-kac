import FengWangKac.LandauWalkCompactness

/-! # The limiting trace, joint continuity and the sharp stopping cap -/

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

namespace Limit

variable (a : Limit 𝓜 B T f)

theorem start (a : Limit 𝓜 B T f) : Start R B T f := (a.p 0).start

theorem initial : a.u 0 = f := by
  funext x
  have ht := a.value 0 (left_mem_Icc.mpr a.start.time.le) x
  simp only [Mesh.initial_curve] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem range (ht : t ∈ Icc 0 T) (x : Velocity) : a.u t x ∈ Icc 0 B := by
  have ht' := a.value t ht x
  constructor
  · exact ge_of_tendsto ht' (Eventually.of_forall fun n => ((a.p n).curve_data t).nonneg x)
  have hb : Tendsto (fun n => B + (a.p n).dt*growth B) atTop (𝓝 B) := by
    simpa using (a.fine.mul_const (growth B)).const_add B
  exact le_of_tendsto_of_tendsto ht' hb
    (Eventually.of_forall fun n => (((a.p n).curve_data t).range x).2)

theorem support (ht : t ∈ Icc 0 T) : Supported (a.u t) R := by
  intro x hx
  exact tendsto_nhds_unique_of_eventuallyEq (a.value t ht x) tendsto_const_nhds
    (Eventually.of_forall fun n => ((a.p n).curve_data t).support x hx)

theorem continuous : ContinuousOn (Function.uncurry a.u) (Icc 0 T ×ˢ univ) := by
  obtain ⟨C,hC,hc⟩ := modulus 𝓜 a.start
  suffices LipschitzOnWith ⟨C,hC.le⟩ (Function.uncurry a.u) (Icc 0 T ×ˢ univ) from this.continuousOn
  apply LipschitzOnWith.of_dist_le_mul
  rintro ⟨s,x⟩ ⟨hs,_⟩ ⟨t,y⟩ ⟨ht,_⟩
  rw [Real.dist_eq]
  have hu := ((a.value s hs x).sub (a.value t ht y)).abs
  have hd := (a.fine.const_mul C).const_add (C * dist (s,x) (t,y))
  rw [mul_zero,add_zero] at hd
  exact le_of_tendsto_of_tendsto hu hd
    (Eventually.of_forall fun n => hc (a.p n) s t hs.1 ht.1 x y)

theorem moving {φ : ℕ → ℕ} {s : ℕ → ℝ} {y : ℕ → Velocity}
    (hφ : Tendsto φ atTop atTop) (ht : t ∈ Icc 0 T) (hs : ∀ n, s n ∈ Icc 0 T)
    (hs' : Tendsto s atTop (𝓝 t)) (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => (a.p (φ n)).curve (s n) (y n)) atTop (𝓝 (a.u t x)) := by
  obtain ⟨C,hC,hc⟩ := modulus 𝓜 a.start
  apply ((a.value t ht x).comp hφ).congr_dist
  have hd := (tendsto_const_nhds (x := (t,x))).dist (hs'.prodMk_nhds hy)
  have he := (hd.const_mul C).add ((a.fine.comp hφ).const_mul C)
  simp only [dist_self,mul_zero,add_zero] at he
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) he
  rw [Real.dist_eq]
  exact hc _ _ _ ht.1 (hs n).1 _ _

end Limit

end Walk

end Landau

end FengWangKac
