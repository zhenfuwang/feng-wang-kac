import FengWangKac.BoltzmannCompactChaosPoint

/-! # Selection of comparison times from any dense set of entropic convergence -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.CompactChaos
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
open Terminal Appendix

def DenseTimes (Z : ∀ n, ℝ → State n) (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ r T : ℝ, 0 ≤ r → r < T → ∃ s ∈ Ioo r T, Point Z u s

theorem dense_of_ae (h : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), Point Z u s) :
    DenseTimes Z u := by
  intro r T hr hT
  have he := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioi_self (b := T) |>.trans
    (Ioi_subset_Ioi hr)) h
  have hm : (volume : Measure ℝ) (Ioo r T) ≠ 0 :=
    (isOpen_Ioo.measure_pos _ (nonempty_Ioo.mpr hT)).ne'
  haveI : NeZero ((volume : Measure ℝ).restrict (Ioo r T)) :=
    ⟨by rwa [Ne,Measure.restrict_eq_zero]⟩
  exact ((ae_restrict_mem measurableSet_Ioo).and he).exists

theorem approach (hP : P.Limit φ u) (hd : DenseTimes Z u) (hT : 0 < T) :
    ∃ times : ℕ → ℝ, (∀ n, times n ∈ Ioo 0 T) ∧ (∀ n, Point Z u (times n)) ∧
      Tendsto times atTop (𝓝 T) ∧
      ∀ᵐ v ∂volume, Tendsto (fun n => u (times n) v) atTop (𝓝 (u T v)) := by
  obtain ⟨r,hr,hl,_⟩ := approaching hP hT
  choose s hs hp using (fun n => hd (r n) T (hr n).1.le (hr n).2)
  have hg (n) := (hr n).1.trans (hs n).1
  have ht : Tendsto s atTop (𝓝 T) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun n => (hs n).1.le) (fun n => (hs n).2.le)
  have hh : Tendsto (fun n => velocityL1 (u (s n)) (u T)) atTop (𝓝 0) := by
    have hh := ((ht.sub_const T).abs).const_mul P.modulus
    rw [sub_self,abs_zero,mul_zero] at hh
    exact squeeze_zero (fun n => velocityL1_nonneg _ _)
      (fun n => hP.lipschitz (hg n).le hT.le) hh
  obtain ⟨p,hm,he⟩ := extract_ae (seq := fun n => u (s n))
    (fun n => (hP.density _ (hg n).le).integrable) (hP.density T hT.le).integrable hh
  exact ⟨s ∘ p,fun n => ⟨hg _,(hs _).2⟩,fun n => hp (p n),ht.comp hm.tendsto_atTop,he⟩

theorem select (hP : P.Limit φ u) (hd : DenseTimes Z u) (hT : 0 < T)
    (hg : RegularSlice g a m L) (hc : charge (u T) g < ε) :
    ∃ s ∈ Ioo 0 T, Point Z u s ∧
      2 * (velocityEntropy (u s) g + (T-s) * Terminal.drift m L b) +
        log (∫ v, g v ^ 2 / u T v) < ε := by
  obtain ⟨ts,ht,hp,hl,he⟩ := approach hP hd hT
  have hu := relative_trace hP (fun n => (ht n).1.le) hT.le he hg
  have hr := hl.const_sub T
  rw [sub_self] at hr
  have hh := ((hu.add (hr.mul_const (Terminal.drift m L b))).const_mul 2).add_const
    (log (∫ v, g v ^ 2 / u T v))
  simp only [zero_mul,add_zero] at hh
  obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds hc)).exists
  exact ⟨ts n,ht n,hp n,hn⟩

end Continuation.CompactChaos
end FengWangKac.Boltzmann
