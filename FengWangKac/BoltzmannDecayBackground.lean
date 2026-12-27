import FengWangKac.BoltzmannDecayDraw
import FengWangKac.BoltzmannRecoilMoment

/-! # Integrable collision backgrounds and transverse displacements -/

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

structure Background (f : Velocity → ℝ) (L : ℝ) : Prop where
  continuous : Continuous f
  nonneg : ∀ v, 0 ≤ f v
  bound : ∀ v, f v ≤ L
  expected : Expected volume f 1

theorem ClassicalFlow.background (h : ClassicalFlow b γ u T L) (hb : b.Folded)
    (hγ : VerySoft γ) (h₀ : PositiveDensity (u 0)) (ht : t ∈ Icc (0:ℝ) T) :
    Background (u t) L := by
  have hs := h.smooth t ht
  refine ⟨hs.continuous,h.nonneg _ ht,?_,
    ⟨h.integrable ht,(h.mass hb hγ ht).trans_le h₀.mass.le⟩⟩
  intro v
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact (hs.value _).trans (mul_le_of_le_one_right hs.nonneg (tail_one _ _))

theorem Background.moment (hf : Background f L) (hγ : VerySoft γ) (v : Velocity) :
    Expected (spinLaw γ) (fun x => spinWeight x * f (partner v x)) (momentCost γ L 1) :=
  hγ.spin_moment v hf.continuous.measurable hf.nonneg hf.bound hf.expected

theorem Background.partner_int (hf : Background f L) (hγ : VerySoft γ) (v : Velocity) :
    Integrable (fun x => f (partner v x)) (spinLaw γ) :=
  (hf.moment hγ v).integrable.mono'
    (hf.continuous.comp (continuous_partner continuous_const continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (hf.nonneg _)).trans_le
      (le_mul_of_one_le_left (hf.nonneg _) (spinWeight_one x)))

def moved (f : Velocity → ℝ) (v : Velocity) (s : ℝ) (x : Spin) :=
  f (v + recoil s x) * f (partner v x)

def incomingMass (f : Velocity → ℝ) (v : Velocity) (x : Spin) :=
  f v * f (partner v x)

theorem Background.moved_int (hf : Background f L) (hγ : VerySoft γ)
    (v : Velocity) (s : ℝ) : Integrable (moved f v s) (spinLaw γ) :=
  (hf.partner_int hγ v).bdd_mul
    (hf.continuous.comp (continuous_const.add (continuous_recoil s))).aestronglyMeasurable
    ⟨L,fun _ => (Real.norm_of_nonneg (hf.nonneg _)).trans_le (hf.bound _)⟩

theorem Background.incoming_int (hf : Background f L) (hγ : VerySoft γ)
    (v : Velocity) : Integrable (incomingMass f v) (spinLaw γ) :=
  (hf.partner_int hγ v).const_mul _

end Decay

end FengWangKac.Boltzmann
