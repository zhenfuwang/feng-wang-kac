import FengWangKac.BoltzmannJumpGapWindow

/-! # Expected cost of large energies and small relative speeds -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {m : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Terminal Appendix
variable {W' : Rate} {z : Event} {H H' : Event → ℝ} {J J' : Pair → ℝ}

def nearSet (i j : Fin n) (m : ℕ) : Set (Configuration n) :=
  {V | ‖V i - V j‖ ≤ width m}

theorem near_meas (i j : Fin n) (m : ℕ) : MeasurableSet (nearSet i j m) :=
  measurableSet_le (by fun_prop) measurable_const

theorem deficit_nn (b : Angular) (m : ℕ) : 0 ≤ deficit b m :=
  integral_nonneg fun _ => (missed_range _ _ _).1

theorem frequency_total (hγ : VerySoft γ) (b : Angular) (h : i ≠ j) (m : ℕ)
    (hV : 0 ≤ F V) :
    ((excluded b γ m).particle h).frequency V * F V ≤
      deficit b m * F V + surface.real univ *
        (width m * (energy (extract i j V) * F V) + (nearSet i j m).indicator F V) := by
  have hb := excluded_bounded b γ m
  change (excluded b γ m).pair.frequency (extract i j V) * F V ≤ _
  have ht := mul_le_mul_of_nonneg_right (hb.bound (extract i j V)) hV
  have hm : 0 ≤ surface.real univ := measureReal_nonneg
  have hd := mul_nonneg (deficit_nn b m) hV
  have hp := width_pos m
  have he : 0 ≤ energy (extract i j V) := add_nonneg (sq_nonneg _) (sq_nonneg _)
  by_cases hc : V ∈ nearSet i j m
  · rw [indicator_of_mem hc]
    exact ht.trans (le_add_of_nonneg_of_le hd (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) hm))
  rw [indicator_of_notMem hc,add_zero]
  by_cases hR : energy (extract i j V) ≤ (m:ℝ)+1
  · change ¬ speed (extract i j V) ≤ width m at hc
    have hr : width m ≤ speed (extract i j V) := (lt_of_not_ge hc).le
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (frequency_interior hγ b hr hR)
      hV) (by positivity)
  have hh : 1 ≤ width m * energy (extract i j V) := by
    rw [width,div_mul_eq_mul_div,one_mul,one_le_div (by positivity)]
    exact (lt_of_not_ge hR).le
  rw [← mul_assoc (width m)]
  exact ht.trans (le_add_of_nonneg_of_le hd (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hV hh) hm))

theorem pair_energy (hf : LogSlice f c C a A L) (hl : ParticleLaw f C a F)
    (i j : Fin n) :
    Expected volume (fun V => energy (extract i j V) * F V)
      (2 * ParticleFI.Marginal.moment f) := by
  have hi := energy_int hf.density hf.bounds
  have ha := ParticleFI.Marginal.single_energy hf.density hi hl i
  have hb := ParticleFI.Marginal.single_energy hf.density hi hl j
  simp only [energy,extract,add_mul]
  refine ⟨ha.1.add hb.1,?_⟩
  rw [integral_add ha.1 hb.1,ha.2,hb.2,two_mul]

def shortfall (f : Velocity → ℝ) (b : Angular) (m : ℕ) :=
  deficit b m + surface.real univ *
    (width m * (2 * ParticleFI.Marginal.moment f) + width m^2 * Fisher.information f)

theorem shortfall_limit (hb : PowerAngles b β ν₀ (π/2) l D) (f : Velocity → ℝ) :
    Tendsto (shortfall f b) atTop (𝓝 0) := by
  simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero] using
    (deficit_limit hb).add (((width_limit.mul_const (2*ParticleFI.Marginal.moment f)).add
      ((width_limit.pow 2).mul_const (Fisher.information f))).const_mul (surface.real univ))

end Late
end FengWangKac.Boltzmann
