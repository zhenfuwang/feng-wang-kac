import FengWangKac.BoltzmannSpreadSurplus

/-! # A lower bound on the angular drift at a spatial contact -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Spread
open LongTime Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {z y : Velocity} {U : Frame} {X₀ : Spin} {κ η d₀ ρ : ℝ} {j₀ k₀ : ℕ}

structure Touch (f : Velocity → ℝ) (v : Velocity) (d : ℝ) : Prop where
  value : f v ≤ d
  second : ∀ z, -(2*d)*‖z‖^2 ≤ f (v+z) + f (v-z) - 2*f v

theorem Touch.pointwise (h : Touch f v d) (hf : Background f L)
    (hs : FoldAngle s) (x : Spin) :
    incoming f v d s x - 8*d*sin s^2 * (x.1^2*f (partner v x)) ≤ reflected f v s x := by
  have hd := (hf.nonneg v).trans h.value
  have he : recoil (-s) x = -recoil s x := by
    rw [recoil,recoil,neg_div,Real.tan_neg,neg_smul]
  have hs' : ‖recoil s x‖^2 ≤ 4*sin s^2*x.1^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hs.recoil_le x) 2).trans_eq ?_
    rw [mul_pow,sq_abs,mul_pow]
    ring
  have hp : max (f (v+recoil s x) - 2*d) 0 - 8*d*sin s^2*x.1^2 ≤
      f (v+recoil s x) + f (v-recoil s x) - 2*f v := by
    rw [sub_le_iff_le_add]
    refine max_le ?_ ?_
    · linarith only [h.value,hf.nonneg (v-recoil s x),show 0 ≤ 8*d*sin s^2*x.1^2 by positivity]
    linarith only [h.second (recoil s x),mul_le_mul_of_nonneg_left hs' hd]
  rw [incoming,surplus,reflected,moved,moved,Decay.incomingMass,he,← sub_eq_add_neg]
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hp (hf.nonneg (partner v x))).trans_eq
    (by ring))

theorem Touch.drift (h : Touch f v d) (hf : Background f L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (hs : FoldAngle s) :
    (∫ x, retainedGain f v d s x ∂spinLaw γ)/2 -
      8*d*moment B*sin s^2 ≤ Decay.angularDrift γ f v s := by
  have hd := (hf.nonneg v).trans h.value
  have hi := incoming_int hf hγ v hd s
  have hm := spin_moment hf hγ hB v
  have hu := integral_mono (hi.sub' (hm.integrable.const_mul (8*d*sin s^2)))
    (hf.reflected_int hγ v s) (h.pointwise hf hs)
  rw [integral_sub hi (hm.integrable.const_mul _),integral_const_mul] at hu
  refine le_trans ?_ (hu.trans (hf.lower_drift hγ hs v))
  apply sub_le_sub
  · rw [retained_eq hf hs,div_le_iff₀ two_pos,mul_comm _ 2]
    exact mul_le_mul_of_nonneg_right (hs.gain_le hγ)
      (integral_nonneg fun _ => mul_nonneg (le_max_right _ _) (hf.nonneg _))
  rw [mul_right_comm (8*d) (moment B)]
  exact mul_le_mul_of_nonneg_left hm.le (by positivity)

end Spread

end FengWangKac.Boltzmann
