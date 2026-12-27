import FengWangKac.BoltzmannDecayBackground
import FengWangKac.BoltzmannDecayFrame

/-! # Changing to the outgoing partner before estimating a density minimum -/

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

def output (f : Velocity → ℝ) (v : Velocity) (s : ℝ) (x : Spin) :=
  f (v + kick s x) * f (partner v x - kick s x)

theorem Background.output_int (hf : Background f L) (hγ : VerySoft γ)
    (hs : 0 < cos (s/2)) (v : Velocity) : Integrable (output f v s) (spinLaw γ) := by
  obtain ⟨T,hT,_,hk,hp⟩ := gain_transform hs γ
  have hi := hT.integrable_comp_of_integrable
    ((hf.moved_int hγ v s).smul_measure ENNReal.ofReal_ne_top)
  simpa only [Function.comp_def,moved,hp,hk,output] using hi

theorem Background.output_eq (hf : Background f L) (γ : ℝ)
    (hs : 0 < cos (s/2)) (v : Velocity) :
    (∫ x, output f v s x ∂spinLaw γ) =
      gainFactor γ s * ∫ x, moved f v s x ∂spinLaw γ := by
  have hc := hf.continuous.measurable
  exact gain_formula hs γ v (F := fun p => f (v+p.2) * f p.1)
    ((hc.comp (measurable_const.add measurable_snd)).mul (hc.comp measurable_fst))

theorem Background.change_int (hf : Background f L) (hγ : VerySoft γ)
    (hs : 0 < cos (s/2)) (v : Velocity) : Integrable (spinChange f v s) (spinLaw γ) :=
  (hf.output_int hγ hs v).sub' (hf.incoming_int hγ v)

theorem Background.integral_change (hf : Background f L) (hγ : VerySoft γ)
    (hs : 0 < cos (s/2)) (v : Velocity) :
    (∫ x, spinChange f v s x ∂spinLaw γ) =
      gainFactor γ s * (∫ x, moved f v s x ∂spinLaw γ) - ∫ x, incomingMass f v x ∂spinLaw γ := by
  rw [← hf.output_eq γ hs v]
  exact integral_sub (hf.output_int hγ hs v) (hf.incoming_int hγ v)

def reflected (f : Velocity → ℝ) (v : Velocity) (s : ℝ) (x : Spin) :=
  moved f v s x + moved f v (-s) x - 2*incomingMass f v x

theorem Background.reflected_int (hf : Background f L) (hγ : VerySoft γ)
    (v : Velocity) (s : ℝ) : Integrable (reflected f v s) (spinLaw γ) :=
  ((hf.moved_int hγ v s).add'' (hf.moved_int hγ v (-s))).sub'
    ((hf.incoming_int hγ v).const_mul 2)

theorem Background.lower_drift (hf : Background f L) (hγ : VerySoft γ)
    (hs : FoldAngle s) (v : Velocity) :
    (∫ x, reflected f v s x ∂spinLaw γ) ≤ angularDrift γ f v s := by
  have hn : 0 < cos (-s/2) := by rw [neg_div,Real.cos_neg]; exact hs.half_pos
  have hp (r : ℝ) : 0 ≤ ∫ x, moved f v r x ∂spinLaw γ :=
    integral_nonneg fun _ => mul_nonneg (hf.nonneg _) (hf.nonneg _)
  have he : gainFactor γ (-s) = gainFactor γ s := by
    rw [gainFactor,neg_div,Real.cos_neg,gainFactor]
  unfold reflected angularDrift
  rw [integral_sub ((hf.moved_int hγ v s).add'' (hf.moved_int hγ v (-s)))
      ((hf.incoming_int hγ v).const_mul 2),integral_const_mul,
    integral_add (hf.moved_int hγ v s) (hf.moved_int hγ v (-s)),
    integral_add (hf.change_int hγ hs.half_pos v) (hf.change_int hγ hn v),
    hf.integral_change hγ hs.half_pos v,hf.integral_change hγ hn v,he]
  linarith only [le_mul_of_one_le_left (hp s) (hs.gain_ge hγ),
    le_mul_of_one_le_left (hp (-s)) (hs.gain_ge hγ)]

end Decay

end FengWangKac.Boltzmann
