import FengWangKac.LandauBootstrapOperator

/-! # First-order time expansion uniform at nearby spatial points -/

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

theorem Rate.increment (h : Rate U u b) (ho : IsOpen U) (hb : Spatial U b)
    (ht : t ∈ U) (x : Velocity) (hε : 0 < ε) :
    ∀ᶠ w : ℝ × Velocity in 𝓝 0,
      ‖u (t+w.1) (x+w.2) - u t (x+w.2) - w.1*b t x‖ ≤ ε * ‖w‖ := by
  have h₀ : (t,x) ∈ U ×ˢ (univ : Set Velocity) := ⟨ht,mem_univ _⟩
  have h₁ := (ho.prod isOpen_univ).mem_nhds h₀
  have hc := hb.continuous.continuousAt h₁
  have he : ∀ᶠ z : ℝ × Velocity in 𝓝 (t,x), z.1 ∈ U ∧ ‖b z.1 z.2 - b t x‖ < ε := by
    filter_upwards [h₁,hc.tendsto.eventually (ball_mem_nhds _ hε)] with z hz hy
    exact ⟨hz.1,by simpa only [mem_ball,dist_eq_norm,Function.uncurry_apply_pair] using hy⟩
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [ball_mem_nhds (0:ℝ × Velocity) hr] with w hw
  rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hw
  have hs (s) (h' : s ∈ ball t r) : s ∈ U ∧ ‖b s (x+w.2) - b t x‖ < ε := by
    apply hh (a := (s,x+w.2))
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨h',by simpa [dist_eq_norm] using hw.2⟩
  have hd (s) (h' : s ∈ ball t r) : HasDerivWithinAt
      (fun a => u a (x+w.2) - a*b t x) (b s (x+w.2) - b t x) (ball t r) s := by
    simpa only [one_mul] using ((h s (hs s h').1 (x+w.2)).sub
      ((hasDerivAt_id' s).mul_const (b t x))).hasDerivWithinAt (s := ball t r)
  have hm := (convex_ball t r).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun s h' => (hs s h').2.le) (mem_ball_self hr)
    (show t+w.1 ∈ ball t r by simpa [mem_ball,dist_eq_norm] using hw.1)
  rw [show u (t+w.1) (x+w.2) - (t+w.1)*b t x - (u t (x+w.2) - t*b t x) =
    u (t+w.1) (x+w.2) - u t (x+w.2) - w.1*b t x by ring,add_sub_cancel_left] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (by rw [Prod.norm_def]; exact le_max_left _ _) hε.le)

end Bootstrap

end Landau

end FengWangKac
