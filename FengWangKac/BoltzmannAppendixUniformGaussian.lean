import FengWangKac.BoltzmannAppendixGaussianData

/-! # Uniform two-sided Gaussian estimates up to the physical stopping time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

/-- The same constants work for every dominated folded angular cutoff. -/
def GaussianWindows (b : Angular) (γ : ℝ) (f : Velocity → ℝ)
    (T B s c K A : ℝ) : Prop :=
  ∃ δ₀ ∈ Ioc (0:ℝ) (min (1/2) s), ∀ b' : Angular, b'.Cutoff → b'.Folded →
    angleMeasure b' ≤ angleMeasure b → ∀ δ ∈ Ioc (0:ℝ) δ₀,
      ∃ u t, u 0 = approximation f s δ ∧ Stopped b' γ u T t s B K ∧
        ∀ r ∈ Icc (0:ℝ) t, TwoGaussians (u r) c K s A

theorem gaussian_windows (b : Angular) (hγ : VerySoft γ)
    (hf : Datum f C a L) (hB : C < B) (hT : 0 < T) (hd : 0 < d) :
    ∃ s ∈ Ioc (0:ℝ) (min d (min 1 (a/2))), ∃ c > 0, ∃ K > 0,
      GaussianWindows b γ f T B s c K (L+1) := by
  let A := initialSize C a
  let K := ceiling b γ B T A
  have ha : 0 < A := initialSize_pos _ _
  have hB' := hf.amplitude.trans hB
  have hk : A < K := ceiling_initial hB'.le ha hT.le _ _
  have hc := hf.slice.bounds.lower_pos
  have hp := hf.decay
  obtain ⟨s,hs,hsmall⟩ := choose_exponent b γ K (show 0 < min d (min 1 (a/2)) by positivity)
  have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨hs.1,(le_min_iff.mp (le_min_iff.mp hs.2).2).1⟩
  have hs'' : s ≤ a/2 := (le_min_iff.mp (le_min_iff.mp hs.2).2).2
  obtain ⟨δ₀,hδ,he⟩ := mixture_range hf hB
  refine ⟨s,hs,_,amplitude_pos (half_pos hc) (Decay.loss b γ B (L+1)+1) T,K,ha.trans hk,
    min δ₀ s,⟨lt_min hδ.1 hs.1,min_le_min hδ.2 le_rfl⟩,?_⟩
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
    hf.slice.bounds).bounds
  rw [← hu] at hi hm h₄ h₅
  obtain ⟨t,hstop⟩ := ho.stopped hb hdom hB' h₄ ha hi hm ht hsmall hw
  exact ⟨u,t,hu,hstop,fun _ hr =>
    hstop.gaussians hb hdom h₅.lower_pos h₅.exponent h₅.lower hr⟩

end Regularized
end Appendix

end FengWangKac.Boltzmann
