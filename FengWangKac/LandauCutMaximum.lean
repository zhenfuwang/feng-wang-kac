import FengWangKac.LandauCutTrace
import FengWangKac.BoltzmannDecayMinimum

/-! # Positive maxima and the one-sided derivative on a closed cylinder -/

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

theorem time_max (ht : t ∈ Ioc 0 T) (hd : HasDerivWithinAt P L (Icc 0 T) t)
    (hm : ∀ r ∈ Icc (0:ℝ) T, P r ≤ P t) : 0 ≤ L := by
  have h := Boltzmann.Decay.derivative_at_minimum ht.1 ht.2 hd.neg
    (fun r hr => neg_le_neg (hm r hr))
  exact neg_nonpos.mp h

theorem cylinder_max (hc : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (he : ∀ r ∈ Icc 0 T, ∀ x, R < ‖x‖ → u r x ≤ K)
    (hi : ∀ x, u 0 x ≤ K) (hs : s ∈ Icc 0 T) (hv : K < u s v) :
    ∃ t ∈ Ioc 0 T, ∃ x, K < u t x ∧ ∀ r ∈ Icc 0 T, ∀ y, u r y ≤ u t x := by
  let A := Icc (0:ℝ) T ×ˢ closedBall (0:Velocity) R
  have hz : ‖v‖ ≤ R := le_of_not_gt fun h => hv.not_ge (he s hs v h)
  have ha : (s,v) ∈ A := ⟨hs,by simpa⟩
  have hb : IsCompact A := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨⟨t,x⟩,ht,hm⟩ := hb.exists_isMaxOn ⟨_,ha⟩
    (hc.mono (prod_mono_right (subset_univ _)))
  have hp : K < u t x := hv.trans_le (@hm (s,v) ha)
  have ht' : 0 < t := ht.1.1.lt_of_ne fun h => by
    change 0 = t at h
    subst t
    exact hp.not_ge (hi x)
  refine ⟨t,⟨ht',ht.1.2⟩,x,hp,?_⟩
  intro r hr y
  rcases le_or_gt ‖y‖ R with hy|hy
  · exact @hm (r,y) ⟨hr,by simpa⟩
  exact (he r hr y hy).trans hp.le

def rescale (u : ℝ → Velocity → ℝ) (ψ : Velocity → ℝ) (d t : ℝ) (x : Velocity) :=
  exp (-d*t)*u t x / ψ x

theorem rescale_le (hp : 0 < ψ x) : rescale u ψ d t x ≤ M ↔ u t x ≤ exp (d*t)*M*ψ x := by
  rw [rescale,div_le_iff₀ hp,neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_assoc]

theorem rescale_eq (hp : 0 < ψ x) : rescale u ψ d t x = M ↔ u t x = exp (d*t)*M*ψ x := by
  rw [rescale,div_eq_iff hp.ne',neg_mul,exp_neg,inv_mul_eq_div,div_eq_iff (exp_pos _).ne',
    mul_comm (M*_ ),mul_assoc]

end Cut

end Landau

end FengWangKac
