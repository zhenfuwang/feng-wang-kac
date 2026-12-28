import FengWangKac.BoltzmannLongBalance

/-! # Uniform absolute entropy control from energy and the entropy identity -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

def logMass (f : Velocity → ℝ) := ∫ v, |log (f v) * f v|

theorem log_lower_bound (hd : 0 < d) (r : ℝ) :
    |log d * d| ≤ log d * d + 2*(r^2*d + exp (-1*r^2)) := by
  have h := Real.log_le_sub_one_of_pos (div_pos (exp_pos (-1*r^2)) hd)
  rw [Real.log_div (exp_pos _).ne' hd.ne',Real.log_exp,
    le_sub_iff_add_le,le_div_iff₀ hd] at h
  exact abs_le.mpr ⟨by linarith only [h,hd],
    le_add_of_nonneg_right (by positivity)⟩

theorem logMass_bound (hf : LogSlice f c C a A L) :
    logMass f ≤ boltzmannEntropy f +
      2*(kinetic f + ∫ v : Velocity, exp (-1*‖v‖^2)) := by
  have he := entropy_integrable hf
  have hi := energy_int hf.density hf.bounds
  have hg := gaussian_integrable_velocity (a := 1) one_pos
  have hj := (hi.add'' hg).const_mul 2
  have hn := integral_mono he.abs (he.add'' hj) (fun v => log_lower_bound (hf.density.pos v) ‖v‖)
  rw [integral_add he hj,integral_const_mul,integral_add hi hg] at hn
  exact hn

theorem uniform_logMass (hu : Regular b γ u) (hb : b.Folded) (hγ : VerySoft γ) :
    ∃ M, ∀ t, 0 ≤ t → logMass (u t) ≤ M := by
  refine ⟨boltzmannEntropy (u 0) +
    2*(kinetic (u 0) + ∫ v : Velocity, exp (-1*‖v‖^2)),fun t ht => ?_⟩
  obtain ⟨_,_,_,_,_,h⟩ := hu t ht
  have hh := right_mem_Icc.mpr ht
  have hi := (entropy_balance h hb hγ hh).2
  have he : kinetic (u t) = kinetic (u 0) := (moments h hb hγ hh).energy
  have hd : 0 ≤ ∫ r in (0:ℝ)..t, dissipationRate b γ (u r) :=
    intervalIntegral.integral_nonneg ht fun r hr => rate_nonneg (hu.density hr.1) b γ
  refine (logMass_bound (h.slice _ hh)).trans ?_
  rw [he]
  exact add_le_add (by linarith only [hi,hd]) le_rfl

end LongTime

end FengWangKac.Boltzmann
