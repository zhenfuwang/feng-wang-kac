import FengWangKac.BoltzmannDecayMass
import FengWangKac.BoltzmannImpactChange

/-! # The two signed scattering angles give the reflected pair -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


namespace Decay
open Sums
open scoped ContDiff
variable {b : Angular} {β : ℝ → ℝ} {γ C D A B K L M R r t s a c T θ l ν : ℝ}
variable {i j k m n : ℕ} {f g h u₀ : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {v w x y z δ η ξ ζ : Velocity} {p q : Pair} {σ : Direction} {W : Rate}
variable {F G H : Pair → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X Y : Spin} {R₀ D₀ M₀ L₀ K₀ A₀ C₀ : ℝ} {ρ : Measure ℝ}

theorem rotated_mirror (U : Frame) (s : ℝ) :
    mirror (rotate U pole) (rotate U (meridian s)) = rotate U (meridian (-s)) := by
  have hd : dot (rotate U pole) (rotate U (meridian s)) = cos s :=
    (dot_turn (frameMap U) (σ := pole) (τ := rotate U pole) rfl (meridian s)).trans
      (dot_meridian s)
  apply Subtype.ext
  rw [mirror_vec,hd]
  change (2*cos s) • frameMap U (pole:Velocity) - frameMap U (circle s) =
    frameMap U (circle (-s))
  rw [← map_smul,← map_sub]
  congr 1
  simp only [circle,Real.cos_neg,Real.sin_neg]
  module

theorem incoming_partner (v : Velocity) (hx : 0 < X.1) :
    incoming (v,partner v X) = rotate X.2 pole := by
  have hr : relative (v,partner v X) = X.1 • (rotate X.2 pole:Velocity) := by
    change v - (v-spoke X 0) = _
    rw [sub_sub_cancel]
    exact spoke_zero _ _
  have hs : speed (v,partner v X) = X.1 := by
    rw [speed,hr,norm_smul,unit_norm,mul_one,Real.norm_of_nonneg hx.le]
  apply Subtype.ext
  rw [incoming_eq (hs.trans_ne hx.ne'),hs,hr,inv_smul_smul₀ hx.ne']

theorem reflected_draw (v : Velocity) (s : ℝ) (hx : 0 < X.1) :
    mirror (incoming (v,(draw v s X).1)) (draw v s X).2 = (draw v (-s) X).2 := by
  rw [draw_partner,incoming_partner v hx]
  exact rotated_mirror _ _

def spinChange (f : Velocity → ℝ) (v : Velocity) (s : ℝ) (x : Spin) :=
  f (v + kick s x) * f (partner v x - kick s x) - f v * f (partner v x)

theorem change_formula (f : Velocity → ℝ) (v : Velocity) (s : ℝ) (hx : 0 < X.1) :
    impactChange f v (draw v s X) = spinChange f v s X := by
  rw [impactChange,draw_outgoing v s hx,draw_partner]
  rfl

end Decay

end FengWangKac.Boltzmann
