import FengWangKac.BoltzmannAppendixDraw

/-! # Nonnegative integrable factors and their translated spin moments -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}

open Decay

structure Input (f : Velocity → ℝ) (B : ℝ) : Prop where
  continuous : Continuous f
  nonneg : ∀ v, 0 ≤ f v
  bounded : ∀ v, f v ≤ B
  integrable : Integrable f

theorem Input.cap (h : Input f B) : 0 ≤ B := (h.nonneg 0).trans (h.bounded 0)

theorem Input.abs (h : Input f B) (v : Velocity) : ‖f v‖ ≤ B :=
  (Real.norm_of_nonneg (h.nonneg v)).trans_le (h.bounded v)

theorem input_of_second (hf : Second 8 f L) (hn : ∀ v, 0 ≤ f v) : Input f L :=
  ⟨hf.continuous,hn,fun v => (le_abs_self _).trans ((hf.value v).trans
    (mul_le_of_le_one_right hf.nonneg (tail_one _ _))),hf.integrable (by decide)⟩

theorem tail_input : Input (tail 8) 1 :=
  ⟨tail_continuous _,fun _ => (tail_pos _ _).le,tail_one _,tail_int (by decide)⟩

def potential (γ : ℝ) (g : Velocity → ℝ) (v : Velocity) :=
  ∫ x, spinWeight x * g (partner v x) ∂spinLaw γ

theorem Input.moment (h : Input g B) (hγ : VerySoft γ) (v : Velocity) :
    Expected (spinLaw γ) (fun x => spinWeight x * g (partner v x))
      (momentCost γ B (∫ w, g w)) :=
  hγ.spin_moment v h.continuous.measurable h.nonneg h.bounded ⟨h.integrable,le_rfl⟩

theorem Input.partner_int (h : Input g B) (hγ : VerySoft γ) (v : Velocity) :
    Integrable (fun x => g (partner v x)) (spinLaw γ) :=
  (h.moment hγ v).integrable.mono'
    (h.continuous.comp (continuous_partner continuous_const continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (h.nonneg _)).trans_le
      (le_mul_of_one_le_left (h.nonneg _) (spinWeight_one x)))

theorem Input.potential_pos (h : Input g B) (γ : ℝ) (v : Velocity) :
    0 ≤ potential γ g v :=
  integral_nonneg fun x => mul_nonneg (zero_le_one.trans (spinWeight_one x)) (h.nonneg _)

def spinProduct (f g : Velocity → ℝ) (z : Velocity × Spin) :=
  f z.1 * (spinWeight z.2 * g (partner z.1 z.2))

theorem Input.spin_int (hf : Input f L) (hg : Input g B) (hγ : VerySoft γ) :
    Integrable (spinProduct f g) (volume.prod (spinLaw γ)) := by
  have hm : Continuous (spinProduct f g) :=
    (hf.continuous.comp continuous_fst).mul ((continuous_spinWeight.comp continuous_snd).mul
      (hg.continuous.comp (continuous_partner continuous_fst continuous_snd)))
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun v =>
    (hg.moment hγ v).integrable.const_mul (f v),?_⟩
  refine (hf.integrable.mul_const (momentCost γ B (∫ w, g w))).mono'
    hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hg.moment hγ v).le (hf.nonneg v))
  rw [← integral_const_mul]
  exact le_of_eq (integral_congr_ae (ae_of_all _ fun x =>
    Real.norm_of_nonneg (mul_nonneg (hf.nonneg _) (mul_nonneg
      (zero_le_one.trans (spinWeight_one x)) (hg.nonneg _)))))

end Appendix

end FengWangKac.Boltzmann
