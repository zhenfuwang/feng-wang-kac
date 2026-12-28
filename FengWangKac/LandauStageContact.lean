import FengWangKac.LandauStageParabola

/-! # Local comparison of uniformly bounded derivative energies -/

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

theorem local_growth (hk : 0 < K) (hl : 0 < L) (hb : 0 < B) (hr : 0 < r) :
    ∃ M > 0, ∃ C > 0, ∀ ⦃x : Velocity⦄ ⦃A τ : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄ ⦃n : ℕ⦄,
      0 ≤ A → Spatial (Icc 0 τ) u → Evolves n K L 0 τ u →
      (∀ t ∈ Icc 0 τ, ∀ v, u t v ≤ B) → (∀ v, ‖v-x‖ ≤ r → u 0 v ≤ A) →
      ∀ t ∈ Icc 0 τ, ∀ v, u t v ≤ parabola x A M C t v := by
  let M := B/r^2
  let C := M*(2*L)+K*(B+1)+1
  have hm : 0 < M := by unfold M; positivity
  have hc : 0 < C := by unfold C; positivity
  refine ⟨_,hm,_,hc,?_⟩
  intro x A τ u n ha hu he h hi s hs v
  let g := fun t y => u t y - parabola x A M C t y
  have hj : Continuous (Function.uncurry (parabola x A M C)) := by
    unfold Function.uncurry parabola
    fun_prop
  have hfar (t) (ht : t ∈ Icc 0 τ) (y) (hy : r < ‖y-x‖) : g t y ≤ 0 := by
    have h₀ : B ≤ M*‖y-x‖^2 :=
      (div_mul_cancel₀ B (pow_ne_zero 2 hr.ne')).symm.trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hy.le _) hm.le)
    exact sub_nonpos.mpr ((h _ ht y).trans (h₀.trans
      (le_add_of_nonneg_right (add_nonneg (mul_nonneg hc.le ht.1) ha))))
  have hin (y) : g 0 y ≤ 0 := by
    rcases le_or_gt ‖y-x‖ r with hy|hy
    · refine sub_nonpos.mpr ((hi y hy).trans ?_)
      simp only [parabola,mul_zero,zero_add]
      exact le_add_of_nonneg_left (by positivity)
    exact hfar _ ⟨le_rfl,hs.1.trans hs.2⟩ y hy
  by_contra! hv
  obtain ⟨t,ht,y,hp,hmax⟩ := cylinder_max (u := g) (R := r+‖x‖)
    (hu.continuous.sub hj.continuousOn) (fun t ht y hy => hfar _ ht y
      (by linarith only [hy,norm_sub_norm_le y x])) hin hs (sub_pos.mpr hv)
  have h₀ := Ioc_subset_Icc_self ht
  have ht' := ht.1
  have hy : 0 < u t y := (show 0 ≤ parabola x A M C t y by unfold parabola; positivity).trans_lt
    (sub_pos.mp hp)
  obtain ⟨X,hx,hg⟩ := he t ht y hy
  have h₁ := time_max ht (hx.sub (parabola_time x A M C t y).hasDerivWithinAt)
    (fun r hr => hmax r hr y)
  have h₂ := growth_contact hg (hu.regular _ h₀) hk hl hm (h _ h₀ y) (fun z => hmax _ h₀ z)
  unfold C at h₁
  linarith only [h₁,h₂]

end Stage

end Landau

end FengWangKac
