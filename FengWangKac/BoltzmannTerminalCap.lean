import FengWangKac.BoltzmannTerminalParticles
import FengWangKac.BoltzmannThermalDerivatives
import FengWangKac.BoltzmannPacketProfile

/-! # Smooth compact perturbations preserving a common Gaussian lower bound -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Terminal
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}

def window (n : ℕ) : ContDiffBump (0 : Velocity) :=
  ⟨(n:ℝ)+1,(n:ℝ)+2,by positivity,by linarith⟩

def trim (n : ℕ) (x : ℝ) := x / (1 + x / ((n:ℝ) + 1))

theorem trim_bounds {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ trim n x ∧ trim n x ≤ x ∧ trim n x ≤ (n:ℝ)+1 := by
  have hn : (0:ℝ) < n + 1 := by positivity
  have ht : 0 < 1 + x / ((n:ℝ)+1) := by positivity
  rw [trim]
  refine ⟨div_nonneg hx ht.le,div_le_self hx (le_add_of_nonneg_right (by positivity)),?_⟩
  rw [div_le_iff₀ ht,mul_add,mul_div_cancel₀ _ hn.ne']
  linarith

def part (a d : ℝ) (n : ℕ) (f : Velocity → ℝ) (v : Velocity) :=
  window n v * trim n (relativeProfile a f v - d)

def clipped (a d : ℝ) (n : ℕ) (f : Velocity → ℝ) (v : Velocity) :=
  thermal a 0 v * (d + part a d n f v)

theorem part_bounds (hd : d ≤ relativeProfile a f v) (n : ℕ) :
    0 ≤ part a d n f v ∧ part a d n f v ≤ relativeProfile a f v - d ∧
    part a d n f v ≤ (n:ℝ)+1 := by
  obtain ⟨hp,hu,hb⟩ := trim_bounds (sub_nonneg.mpr hd) n
  have he := mul_le_of_le_one_left hp ((window n).le_one (x := v))
  exact ⟨mul_nonneg (window n).nonneg hp,he.trans hu,he.trans hb⟩

theorem clipped_bounds (ha : 0 < a) (hd : d ≤ relativeProfile a f v) (n : ℕ) :
    thermal a 0 v*d ≤ clipped a d n f v ∧ clipped a d n f v ≤ f v ∧
      clipped a d n f v ≤ thermal a 0 v * (d + ((n:ℝ)+1)) := by
  have hp := (thermal_density ha 0).pos v
  obtain ⟨hl,hu,hb⟩ := part_bounds hd n
  refine ⟨mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hl) hp.le,?_,
    mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) hp.le⟩
  have he : d + part a d n f v ≤ relativeProfile a f v := by linarith only [hu]
  exact (mul_le_mul_of_nonneg_left he hp.le).trans_eq (mul_div_cancel₀ _ hp.ne')

theorem part_smooth (ha : 0 < a) (hf : ContDiff ℝ 2 f)
    (hl : ∀ v, d ≤ relativeProfile a f v) (n : ℕ) :
    ContDiff ℝ 2 (part a d n f) ∧ HasCompactSupport (part a d n f) := by
  have hc : ContDiff ℝ 2 (fun v => relativeProfile a f v - d) :=
    (hf.div (thermal_smooth a) fun v => ((thermal_density ha 0).pos v).ne').sub contDiff_const
  have hb : ContDiff ℝ 2 (window n) := (window n).contDiff
  refine ⟨hb.mul (hc.div (contDiff_const.add (hc.div_const _)) ?_),
    (window n).hasCompactSupport.mul_right⟩
  intro v
  have hp := sub_nonneg.mpr (hl v)
  positivity

theorem clipped_limit (ha : 0 < a) (f : Velocity → ℝ) (v : Velocity) (d : ℝ) :
    Tendsto (fun n => clipped a d n f v) atTop (𝓝 (f v)) := by
  have hp := (thermal_density ha 0).pos v
  have hw : Tendsto (fun n => window n v) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖v‖)] with n hn
    exact ((window n).one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hn.trans (le_add_of_nonneg_right zero_le_one))).symm
  let x := relativeProfile a f v - d
  have hh : Tendsto (fun n : ℕ => x / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop)
  have hy : Tendsto (fun n => trim n x) atTop (𝓝 x) := by
    simpa only [add_zero,div_one,trim,Pi.div_def] using
      (tendsto_const_nhds (x := x)).div (hh.const_add 1) (by norm_num)
  simpa only [one_mul,x,add_sub_cancel,relativeProfile,mul_div_cancel₀ _ hp.ne',add_sub_cancel_left,
    add_sub_cancel_right,add_sub_assoc] using
    (((hw.mul hy).const_add d).const_mul (thermal a 0 v))

end Continuation.Terminal
end FengWangKac.Boltzmann
