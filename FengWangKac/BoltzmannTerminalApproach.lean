import FengWangKac.BoltzmannTerminalTrace
import FengWangKac.BoltzmannTerminalSwitch

/-! # A short interval where the comparison yields the target entropy tolerance -/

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

open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}

theorem approaching (hP : P.Limit φ u) (hT : 0 < T) :
    ∃ times : ℕ → ℝ, (∀ n, times n ∈ Ioo 0 T) ∧ Tendsto times atTop (𝓝 T) ∧
      ∀ᵐ v ∂volume, Tendsto (fun n => u (times n) v) atTop (𝓝 (u T v)) := by
  let t' (n : ℕ) := T - T / ((n:ℝ) + 2)
  have ht (n) : t' n ∈ Ioo 0 T := by
    have hd : 1 < (n:ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨sub_pos.mpr (div_lt_self hT hd),sub_lt_self T (by positivity)⟩
  have hl : Tendsto t' atTop (𝓝 T) := by
    have hd : Tendsto (fun n : ℕ => (n:ℝ) + 2) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_two) tendsto_natCast_atTop_atTop
    simpa only [sub_zero] using
      ((tendsto_const_nhds (x := T)).div_atTop hd).const_sub T
  have hh : Tendsto (fun n => velocityL1 (u (t' n)) (u T)) atTop (𝓝 0) := by
    have hh := ((hl.sub_const T).abs).const_mul P.modulus
    rw [sub_self,abs_zero,mul_zero] at hh
    exact squeeze_zero (fun n => velocityL1_nonneg _ _)
      (fun n => hP.lipschitz (ht n).1.le hT.le) hh
  obtain ⟨r,hr,he⟩ := extract_ae (seq := fun n => u (t' n))
    (fun n => (hP.density _ (ht n).1.le).integrable) (hP.density T hT.le).integrable hh
  exact ⟨t' ∘ r,fun n => ht (r n),hl.comp hr.tendsto_atTop,he⟩

def tailCost (M L d : ℝ) (f g : Velocity → ℝ) (r : ℝ) :=
  log ((∫ v, g v ^ 2 / f v) + (L/d)^2 * (M * r))

def drift (m L : ℝ) (b : Angular) := gainConstant m L b.betaTwo / 2

theorem select_time (hP : P.Limit φ u) (hT : 0 < T)
    (hf : Base (u T) a d) (hg : RegularSlice g a m L) (hc : charge (u T) g < ε) :
    ∃ s ∈ Ioo 0 T, 2 * (velocityEntropy (u s) g + (T-s) * drift m L b) +
      tailCost P.modulus L d (u T) g (T-s) < ε := by
  obtain ⟨times,ht,hl,he⟩ := approaching hP hT
  have hu := relative_trace hP (fun n => (ht n).1.le) hT.le he hg
  have hr := hl.const_sub T
  rw [sub_self] at hr
  have hp := (enclosed hf hg).sq_pos (hf.min hg.floor)
  have hv := (Tendsto.const_add (∫ v, g v^2 / u T v)
    ((hr.const_mul P.modulus).const_mul ((L/d)^2))).log (by simpa only [mul_zero,add_zero] using hp.ne')
  have hh := ((hu.add (hr.mul_const (drift m L b))).const_mul 2).add hv
  simp only [mul_zero,zero_mul,add_zero] at hh
  obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds hc)).exists
  exact ⟨times n,ht n,hn⟩

end Continuation.Terminal
end FengWangKac.Boltzmann
