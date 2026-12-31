import FengWangKac.BoltzmannHSUkClosure

/-! # Uniform cutoff windows for a sequence of initial densities -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
namespace Late
open Critical
variable {γ₀ γ₁ γ₂ : ℝ}

variable {I N : ℝ}
open Appendix Regularized Regularized.Transport
open Higher HigherBernstein Bernstein Decay

theorem gaussian_family (b : Angular) (hγ : VerySoft γ)
    (h : ∀ n, Datum (seq n) C a L) (hslice : ∀ n, LogSlice (seq n) c C a (L+1) L)
    (hB : C < B) (hT : 0 < T) (hd : 0 < d) :
    ∃ s ∈ Ioc (0:ℝ) (min d (min 1 (a/2))), ∃ c' > 0, ∃ K > 0,
      ∀ n, GaussianWindows b γ (seq n) T B s c' K (L+1) := by
  have hf := h 0
  let A := initialSize C a
  let K := ceiling b γ B T A
  have ha : 0 < A := initialSize_pos _ _
  have hB' := hf.amplitude.trans hB
  have hk : A < K := ceiling_initial hB'.le ha hT.le _ _
  have hc := (hslice 0).bounds.lower_pos
  have hp := hf.decay
  obtain ⟨s,hs,hsmall⟩ := choose_exponent b γ K (show 0 < min d (min 1 (a/2)) by positivity)
  have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨hs.1,(le_min_iff.mp (le_min_iff.mp hs.2).2).1⟩
  have hs'' : s ≤ a/2 := (le_min_iff.mp (le_min_iff.mp hs.2).2).2

  refine ⟨s,hs,_,amplitude_pos (half_pos hc) (Decay.loss b γ B (L+1)+1) T,K,ha.trans hk,?_⟩
  intro i
  have hf := h i
  obtain ⟨δ₀,hδ,he⟩ := mixture_range hf hB
  refine ⟨min δ₀ s,⟨lt_min hδ.1 hs.1,min_le_min hδ.2 le_rfl⟩,?_⟩
  intro b' hb' hb hdom δ hδ'
  have h₀ : δ ∈ Ioc (0:ℝ) δ₀ := ⟨hδ'.1,(le_min_iff.mp hδ'.2).1⟩
  have h₁ : δ ∈ Ioc (0:ℝ) (1/2) := ⟨h₀.1,h₀.2.trans hδ.2⟩
  have h₂ : δ ∈ Ioc (0:ℝ) 1 := ⟨h₁.1,by linarith only [h₁.2]⟩
  have h₃ : startPrice C (a/2) ≤ K := (le_max_left _ _).trans hk.le
  obtain ⟨u,τ,ht,hu,ho,hw⟩ := orbit_until hb' hγ hf hs' (half_pos hp)
    (by linarith only [hs'']) h₂ h₃ hT
  obtain ⟨hi,hm⟩ := initial_size_bounds hf hs' hs'' h₁
  have h₄ := he s hs' δ h₀
  have h₅ := (initial_slice hf hs' (by linarith only [hs'',hp]) (Ioc_subset_Icc_self h₁)
    (hslice i).bounds).bounds
  rw [← hu] at hi hm h₄ h₅
  obtain ⟨t,hstop⟩ := ho.stopped hb hdom hB' h₄ ha hi hm ht hsmall hw
  exact ⟨u,t,hu,hstop,fun _ hr =>
    hstop.gaussians hb hdom h₅.lower_pos h₅.exponent h₅.lower hr⟩

theorem common_windows (h : ∀ n, GaussianWindows b γ (seq n) T B s c C A)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hf : ∀ n, Datum (seq n) C' a L) (hT : 0 ≤ T)
    (hs : s ∈ Ioc (0:ℝ) 1) (ha : s ≤ a) :
    ∃ L', ∀ n, UniformWindows b γ (seq n) hb.exponent.1 T B s c C s A L' := by
  obtain ⟨M,hm,h₁⟩ := slope_principle hb hγ c C s A
  have hk := (jetStart_pos hs.1 (initialCost L)).le.trans (slopeBudget_lower hs.1 hm hT _)
  obtain ⟨N,hn,h₂⟩ := bend_principle hb hγ c C s A _ hk
  refine ⟨Regularized.jetCost c C s A (bendBudget s (initialCost L) T M N),?_⟩
  intro i
  obtain ⟨δ₀,hδ,hu⟩ := h i
  have hf := hf i
  refine ⟨1,zero_lt_one,δ₀,hδ.1,fun ε he δ hd => ?_⟩
  have hc := hb.tilted_cutoff he.1
  have hfold := tilt_folded hb.folded hb.exponent.1 he.1 (π/2)
  have hdom : angleMeasure (tilted b (π/2) hb.exponent.1 he.1) ≤ angleMeasure b := by
    rw [tilted_angles]
    exact regularAngles_le hb.exponent.1 he.1 b (π/2)
  obtain ⟨u,t,hi,hw,hf'⟩ := hu _ hc hfold hdom _ hd
  have hj := initial_datum hf hs ha
    (show δ ∈ Icc (0:ℝ) (1/2) from ⟨hd.1.le,hd.2.trans (hδ.2.trans (min_le_left _ _))⟩)
  rw [← hi] at hj
  obtain ⟨C₀,L₀,hd₀⟩ := hw.orbit.rough
  exact ⟨u,t,hw.time.2,hi,hw.orbit.uniform_window hfold hw.time.2 hj hf' hm hn
    (fun r hr => h₁ ε he.1 (u r) (hf' r hr) C₀ L₀ (hd₀ r hr))
    (fun r hr => h₂ ε he.1 (u r) (hf' r hr) C₀ L₀ (hd₀ r hr)),hw.reaches⟩

end Late
end Continuation
end FengWangKac.Boltzmann
