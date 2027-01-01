import FengWangKac.BoltzmannCompactChaosJoint

/-! # Joint convergence on a closed interval from chaos up to its right endpoint -/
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

variable {idx : ℕ → ℕ}

namespace Window

theorem approach_interval (hP : P.Limit φ u) (hs : 0 < s) (hT : s < T) (ht : T ≤ t)
    (hd : ∀ᵐ r ∂volume.restrict (Ioo s t), Point Z u r) :
    ∃ times : ℕ → ℝ, (∀ n, times n ∈ Ioo s T) ∧ (∀ n, Point Z u (times n)) ∧
      Tendsto times atTop (𝓝 T) ∧
      ∀ᵐ v ∂volume, Tendsto (fun n => u (times n) v) atTop (𝓝 (u T v)) := by
  obtain ⟨r,hr,hl,_⟩ := approaching hP (hs.trans hT)
  have pick (n) : ∃ y ∈ Ioo (max s (r n)) T, Point Z u y := by
    have ha := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo (le_max_left _ (r n)) ht) hd
    have hm : (volume : Measure ℝ) (Ioo (max s (r n)) T) ≠ 0 :=
      (isOpen_Ioo.measure_pos _ (nonempty_Ioo.mpr (max_lt hT (hr n).2))).ne'
    haveI : NeZero ((volume : Measure ℝ).restrict (Ioo (max s (r n)) T)) :=
      ⟨by rwa [Ne,Measure.restrict_eq_zero]⟩
    exact ((ae_restrict_mem measurableSet_Ioo).and ha).exists
  choose y hy he using pick
  have hg (n) := (le_max_left _ _).trans_lt (hy n).1
  have hl' : Tendsto y atTop (𝓝 T) := tendsto_of_tendsto_of_tendsto_of_le_of_le hl
    tendsto_const_nhds (fun n => (le_max_right _ _).trans (hy n).1.le) (fun n => (hy n).2.le)
  have hv := variation hP (hs.trans hT).le (fun n => (hs.trans (hg n)).le) hl'
  obtain ⟨p,hm,ha⟩ := extract_ae (seq := fun n => u (y n))
    (fun n => (hP.density _ (hs.trans (hg n)).le).integrable)
    (hP.density T (hs.trans hT).le).integrable hv
  exact ⟨y ∘ p,fun n => ⟨hg _,(hy _).2⟩,fun n => he _,hl'.comp hm.tendsto_atTop,ha⟩

theorem joint (hP : P.Limit φ u) (hf : Datum f C a L) (hb : b.Folded)
    (hγ : VerySoft γ) (hs : 0 < s) (_ht : s < t)
    (hp : Point (particles hf.slice hb hγ) (version P φ) s)
    (hd : ∀ᵐ r ∂volume.restrict (Ioo s t), Point (particles hf.slice hb hγ) (version P φ) r)
    (hT : T ∈ Icc s t) (hx : ∀ n, times n ∈ Icc s t) (hl : Tendsto times atTop (𝓝 T))
    (hi : Tendsto idx atTop atTop) (hε : 0 < ε) :
    ∀ᶠ n in atTop, entropyAt (particles hf.slice hb hγ) (version P φ) (idx n) (times n) < ε := by
  apply joint_from hP hf hb hγ (hs.trans_le hT.1) (fun n => hs.le.trans (hx n).1) hl hi hε
  intro a m L g hg hc
  rcases hT.1.eq_or_lt with he|he
  · subst T
    exact ⟨s,hs.le,Eventually.of_forall fun n => (hx n).1,hp,
      by simpa only [sub_self,zero_mul,add_zero,Terminal.charge] using hc⟩
  have h₀ := hs.trans he
  have hw := version_limit hP
  obtain ⟨ts,h₁,h₄,h₂,h₃⟩ := approach_interval hw hs he hT.2 hd
  have hu := relative_trace hw (fun n => hs.le.trans (h₁ n).1.le) h₀.le h₃ hg
  have hr := h₂.const_sub T
  rw [sub_self] at hr
  have hh := ((hu.add (hr.mul_const (Terminal.drift m L b))).const_mul 2).add_const
    (log (∫ v, g v ^ 2 / version P φ T v))
  simp only [zero_mul,add_zero] at hh
  obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds hc)).exists
  exact ⟨ts n,hs.le.trans (h₁ n).1.le,(hl.eventually (lt_mem_nhds (h₁ n).2)).mono fun _ h => h.le,
    h₄ n,hn⟩

theorem compact (hP : P.Limit φ u) (hf : Datum f C a L) (hb : b.Folded)
    (hγ : VerySoft γ) (hs : 0 < s) (ht : s < t)
    (hp : Point (particles hf.slice hb hγ) (version P φ) s)
    (hd : ∀ᵐ r ∂volume.restrict (Ioo s t), Point (particles hf.slice hb hγ) (version P φ) r)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r ∈ Icc s t, entropyAt (particles hf.slice hb hγ) (version P φ) n r ≤ ε := by
  by_contra he
  obtain ⟨idx,hi,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp he)
  push_neg at hbad
  choose times hx hh using hbad
  obtain ⟨T,hT,ψ,hψ,hl⟩ := isCompact_Icc.tendsto_subseq hx
  obtain ⟨n,hn⟩ := (joint hP hf hb hγ hs ht hp hd hT (times := times ∘ ψ)
    (fun n => hx (ψ n)) hl (hi.tendsto_atTop.comp hψ.tendsto_atTop) hε).exists
  exact (hh (ψ n)).not_ge hn.le

end Window
end Continuation.CompactChaos
end FengWangKac.Boltzmann
