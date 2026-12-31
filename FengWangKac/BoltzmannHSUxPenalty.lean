import FengWangKac.BoltzmannHSUwChain
import FengWangKac.BoltzmannHSUtStrong
import FengWangKac.BoltzmannHSUqPositive
import FengWangKac.BoltzmannCenterTransfer
import FengWangKac.SharpSmoothProductLaw

/-! # A time-integrable square criterion for the centered collision kernel -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Fluctuation
open Viscosity Viscosity.StrongLimit JointEntropyPair Sharp Sharp.Rosenthal Sums Appendix LongTime

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
/-- A deterministic bound on the Hilbert-Schmidt norm of the canonical kernel
under two independent draws from the reference solution. -/
def SquareAt (W : Rate) (f : Velocity → ℝ) (R : ℝ) :=
  Expected ((velocityLaw f).prod (velocityLaw f)) (fun p => centered W f p ^ 2) (R^2)

/-- Only time integrability of the norm is required. -/
structure Envelope (W : Rate) (u : ℝ → Velocity → ℝ) (T : ℝ) (Z : ℝ → ℝ) : Prop where
  measurable : Measurable Z
  integrable : IntegrableOn Z (Ioc 0 T)
  positive : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 < Z t
  square : ∀ᵐ t ∂volume.restrict (Ioc 0 T), SquareAt W (u t) (Z t)

def SquareCriterion (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) :=
  ∀ T : ℝ, 0 < T → ∃ Z, Envelope (full b γ) u T Z

def penalty (W : Rate) (n r : ℕ) (f : Velocity → ℝ) (R : ℝ) :=
  max ((∫ V : Configuration n, max (|stat n (centered W f) V| - cutoff r R) 0 *
    tensorDensity f V) - cutoff r R * (1/4)^r) 0

theorem tensor_law (hf : PositiveDensity f) (F : Configuration n → ℝ) :
    (∫ V, F V ∂law (hf.law : Measure Velocity) n) = ∫ V, F V * tensorDensity f V := by
  change (∫ V, F V ∂Measure.pi fun _ => (hf.law : Measure Velocity)) = _
  rw [← hf.tensor_law n]
  exact ParticleFisher.integral_law (tensorDensity_integrable hf.integrable)
    (ae_of_all _ fun V => (tensorDensity_pos hf.pos V).le) F

theorem penalty_eq (W : Rate) (hf : PositiveDensity f) (n r : ℕ) (R : ℝ) :
    penalty W n r f R = error n r (hf.law : Measure Velocity) (centered W f) R := by
  rw [error,excess,tensor_law hf,penalty]

theorem penalty_nonneg (W : Rate) (n r : ℕ) (f : Velocity → ℝ) (R : ℝ) :
    0 ≤ penalty W n r f R := le_max_right _ _

theorem centered_joint (W : Rate) (hu : Measurable (Function.uncurry u)) :
    Measurable (fun z : ℝ × Pair => centered W (u z.1) z.2) := by
  have hp (P : Event → Pair) (hP : Measurable P) :
      Measurable (fun z : ℝ × Event => product (u z.1) (u z.1) (P z.2)) :=
    (hu.comp (measurable_fst.prodMk ((hP.comp measurable_snd).fst))).mul
      (hu.comp (measurable_fst.prodMk ((hP.comp measurable_snd).snd)))
  have ha : Measurable after := by
    rw [show after = before ∘ reversal from funext fun x => (before_reverse x).symm]
    exact measurable_fst.comp reversal.measurable
  have hr : Measurable (fun z : ℝ × Event => W z.2 * (gainRatio (u z.1) z.2 - 1)) :=
    (W.measurable.comp measurable_snd).mul
      (((hp after ha).div (hp before measurable_fst)).sub measurable_const)
  have he : Measurable (fun z : ℝ × Pair => Boltzmann.excess W (u z.1) z.2) :=
    ((hr.comp (show Measurable (fun z : (ℝ × Pair) × Direction => (z.1.1,z.1.2,z.2))
      by fun_prop)).stronglyMeasurable.integral_prod_right' (ν := surface)).measurable
  have hg : Measurable (fun z : (ℝ × Velocity) × Velocity =>
      Boltzmann.excess W (u z.1.1) (z.1.2,z.2) * u z.1.1 z.2) :=
    (he.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).mul
      (hu.comp (measurable_fst.fst.prodMk measurable_snd))
  have hq : Measurable (fun z : ℝ × Velocity => projection W (u z.1) z.2) :=
    (hg.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  exact (he.sub (hq.comp (measurable_fst.prodMk measurable_snd.fst))).sub
    (hq.comp (measurable_fst.prodMk measurable_snd.snd))

theorem stat_joint (W : Rate) (hu : Measurable (Function.uncurry u)) (n : ℕ) :
    Measurable (fun z : ℝ × Configuration n => stat n (centered W (u z.1)) z.2) := by
  have he := centered_joint W hu
  simp only [stat,Sums.pairSum,← sum_edges]
  exact measurable_const.mul (Finset.measurable_fun_sum _ fun e _ =>
    he.comp (measurable_fst.prodMk (((measurable_pi_apply e.1).comp measurable_snd).prodMk
      ((measurable_pi_apply e.2).comp measurable_snd))))

theorem tensor_joint (hu : Measurable (Function.uncurry u)) (n : ℕ) :
    Measurable (fun z : ℝ × Configuration n => tensorDensity (u z.1) z.2) :=
  Finset.measurable_fun_prod _ (fun i _ =>
    hu.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

theorem penalty_meas (W : Rate) (hu : Measurable (Function.uncurry u))
    (hZ : Measurable Z) (n r : ℕ) :
    Measurable (fun t => penalty W n r (u t) (Z t)) := by
  have hk : Measurable (fun t => cutoff r (Z t)) := by unfold cutoff; fun_prop
  have hi := ((((stat_joint W hu n).abs.sub (hk.comp measurable_fst)).max
    (measurable_const (a := (0:ℝ)))).mul (tensor_joint hu n))
  exact (((hi.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable).sub
    (hk.mul measurable_const)).max measurable_const

end FengWangKac.Boltzmann.Continuation.Fluctuation
