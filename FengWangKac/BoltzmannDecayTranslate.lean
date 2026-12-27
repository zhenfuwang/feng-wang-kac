import FengWangKac.BoltzmannDecayCollision

/-! # At fixed relative velocity a translation moves both outgoing velocities -/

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

def slide (x : Velocity) (p : Pair) := (p.1+x,p.2+x)

theorem slide_relative (x : Velocity) (p : Pair) : relative (slide x p) = relative p := by
  simp [relative,slide]

theorem slide_speed (x : Velocity) (p : Pair) : speed (slide x p) = speed p := by
  rw [speed,slide_relative,speed]

theorem slide_incoming (x : Velocity) (p : Pair) : incoming (slide x p) = incoming p := by
  apply Subtype.ext
  by_cases h : speed p = 0 <;> simp [incoming,slide_speed,slide_relative,h]

theorem slide_outgoing (x : Velocity) (p : Pair) (σ : Direction) :
    outgoing (slide x p) σ = slide x (outgoing p σ) := by
  have hs : shift (slide x p) σ = shift p σ := by
    rw [shift,slide_speed,slide_incoming,shift]
  rw [outgoing_shift,outgoing_shift,hs]
  apply Prod.ext <;> simp only [slide] <;> abel

theorem slide_rate (b : Angular) (γ : ℝ) (x : Velocity) (p : Pair) (σ : Direction) :
    full b γ (slide x p,σ) = full b γ (p,σ) := by
  simp only [full,isotropic,cosine,slide_speed,slide_incoming]

theorem slide_flux (b : Angular) (γ : ℝ) (x : Velocity) (p : Pair) (σ : Direction)
    (f g : Velocity → ℝ) :
    flux (full b γ) f g (slide x p) σ =
      flux (full b γ) (translate x f) (translate x g) p σ := by
  simp only [flux,slide_rate,mirrorSum,slide_incoming,slide_outgoing]
  rfl

theorem slide_collision (b : Angular) (γ : ℝ) (x v : Velocity) (f g : Velocity → ℝ) :
    collision (full b γ) f g (v+x) =
      collision (full b γ) (translate x f) (translate x g) v := by
  rw [collision,collision,← integral_add_right_eq_self
    (fun w => paired (full b γ) f g (v+x,w)) x]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  change paired (full b γ) f g (slide x (v,w)) = _
  simp_rw [paired,slide_flux]

end Decay

end FengWangKac.Boltzmann
