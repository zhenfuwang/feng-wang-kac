import FengWangKac.BoltzmannHSUcPulse

/-! # Commuting finite differences with the two collision integrals -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

open Decay

section
variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {F G : ι → Velocity → ℝ}

/-- Integrability and the integral formula, simultaneously in the velocity variable. -/
structure Through (μ : Measure ι) (F : ι → Velocity → ℝ) (f : Velocity → ℝ) : Prop where
  int : ∀ v, Integrable (fun x => F x v) μ
  eq : ∀ v, f v = ∫ x, F x v ∂μ

theorem Through.difference (h : Through μ F f) (ξ : Velocity) (p : ℝ) :
    Through μ (fun x => diff ξ p (F x)) (diff ξ p f) := by
  refine ⟨fun v => ((h.int (v+p • ξ)).sub' (h.int v)).div_const p,fun v => ?_⟩
  simp only [diff]
  rw [integral_div,integral_sub (h.int _) (h.int _),h.eq,h.eq]

theorem Through.subtract (h : Through μ F f) (h' : Through μ G g) :
    Through μ (fun x v => F x v - G x v) (fun v => f v - g v) := by
  refine ⟨fun v => (h.int v).sub' (h'.int v),fun v => ?_⟩
  rw [integral_sub (h.int _) (h'.int _),h.eq,h'.eq]

theorem Through.quotient (h : Through μ F f) (ξ η : Velocity) (p q p' q' : ℝ) :
    Through μ (fun x => gap ξ η p q p' q' (F x)) (gap ξ η p q p' q' f) :=
  ((h.difference η q).difference ξ p).subtract ((h.difference η q').difference ξ p')

theorem gap_add (ξ η : Velocity) (p q p' q' : ℝ) (f g : Velocity → ℝ) (v : Velocity) :
    gap ξ η p q p' q' (fun w => f w + g w) v =
      gap ξ η p q p' q' f v + gap ξ η p q p' q' g v := by
  simp only [gap,mixed,diff]
  ring

theorem gap_scale (ξ η : Velocity) (p q p' q' : ℝ) (C : ℝ) (f : Velocity → ℝ) (v : Velocity) :
    gap ξ η p q p' q' (fun w => C * f w) v = C * gap ξ η p q p' q' f v := by
  simp only [gap,mixed,diff]
  ring

end

def sample (γ s : ℝ) (X : Spin) (f : Velocity → ℝ) :=
  pulse (gainFactor γ s) (recoil s X) (-spoke X 0) f

theorem sample_eq (γ s : ℝ) (X : Spin) (f : Velocity → ℝ) (v : Velocity) :
    sample γ s X f v = gainFactor γ s * moved f v s X - Decay.incomingMass f v X := by
  simp only [sample,pulse,response,moved,Decay.incomingMass,partner,sub_eq_add_neg]
  ring

theorem through_spin (hf : Background f M) (hγ : VerySoft γ) (hs : FoldAngle s) :
    Through (spinLaw γ) (fun X v => sample γ s X f v + sample γ (-s) X f v)
      (fun v => Decay.angularDrift γ f v s) := by
  have hi (v : Velocity) (t : ℝ) : Integrable (fun X => sample γ t X f v) (spinLaw γ) := by
    simp_rw [sample_eq]
    exact ((hf.moved_int hγ v t).const_mul _).sub' (hf.incoming_int hγ v)
  refine ⟨fun v => (hi v s).add (hi v (-s)),fun v => ?_⟩
  have hn : 0 < cos (-s/2) := by rw [neg_div,Real.cos_neg]; exact hs.half_pos
  have he (t : ℝ) (ht : 0 < cos (t/2)) :
      (∫ X, sample γ t X f v ∂spinLaw γ) = ∫ X, spinChange f v t X ∂spinLaw γ := by
    simp_rw [sample_eq]
    rw [integral_sub ((hf.moved_int hγ v t).const_mul _) (hf.incoming_int hγ v),
      integral_const_mul,hf.integral_change hγ ht v]
  rw [integral_add (hi v s) (hi v (-s)),he s hs.half_pos,he (-s) hn,
    Decay.angularDrift,integral_add (hf.change_int hγ hs.half_pos v) (hf.change_int hγ hn v)]

theorem through_angle (hf : Second 8 f M) (hγ : VerySoft γ) (hb : b.Folded) :
    Through (angleMeasure b) (fun s v => (1/2:ℝ)*Decay.angularDrift γ f v s)
      (collision (full b γ) f f) := by
  have he := hf.frame (k := 4) hb hγ le_rfl
  refine ⟨fun v => ((he v).1.const_mul _),fun v => ?_⟩
  rw [integral_const_mul,(he v).2]

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann
