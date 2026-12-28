import FengWangKac.BoltzmannLongDissipation

/-! # The entropy chain rule up to the initial time -/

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

def boltzmannEntropy (f : Velocity → ℝ) := ∫ v, log (f v) * f v

theorem entropy_integrable (hf : LogSlice f c C a A L) :
    Integrable (fun v => log (f v) * f v) := by
  simpa only [pow_one] using log_int hf.density hf.bounds hf.density hf.bounds
    (by decide : 0 < 1)

theorem slice_derivative (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (v : Velocity) (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun s => u s v) (softQ b γ (u t) v) t := by
  have hc := Spread.collision_continuous hu hb hγ v
  have hi : IntervalIntegrable (fun r => softQ b γ (u r) v) volume 0 t :=
    (hc.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have ho := hc.mono Ioo_subset_Icc_self
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (ho.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (ho.continuousAt (isOpen_Ioo.mem_nhds ht))
  refine (hd.const_add (u 0 v)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact hu.equation v s (Ioo_subset_Icc_self hs)

theorem entropy_chain (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (v : Velocity) (ht : t ∈ Icc (0:ℝ) T) :
    (∫ r in (0:ℝ)..t, entropySlope (u r) v * softQ b γ (u r) v) =
      log (u t v)*u t v - log (u 0 v)*u 0 v := by
  have hs := Icc_subset_Icc_right (a := (0:ℝ)) ht.2
  have hc := (hu.continuous_time v).mono hs
  have hp (r) (hr : r ∈ Icc (0:ℝ) t) := ((hu.slice r (hs hr)).density.pos v).ne'
  have hl := hc.log hp
  have hi : ContinuousOn (fun r => entropySlope (u r) v * softQ b γ (u r) v) (Icc 0 t) :=
    (hl.add continuousOn_const).mul ((Spread.collision_continuous hu hb hγ v).mono hs)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hl.mul hc)
    (fun r hr => ?_) (hi.intervalIntegrable_of_Icc ht.1)
  have hd := slice_derivative hu hb hγ v ⟨hr.1,hr.2.trans_le ht.2⟩
  have hn := hp r (Ioo_subset_Icc_self hr)
  convert (hd.log hn).mul hd using 1
  unfold entropySlope
  field_simp
  ring

end LongTime

end FengWangKac.Boltzmann
