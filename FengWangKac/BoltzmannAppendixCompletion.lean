import FengWangKac.BoltzmannAppendixStopping

/-! # Local existence and continuation from stopped approximations -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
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
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ} {P : Velocity →L[ℝ] ℝ}

theorem Scheme.stopped (hs : Scheme b γ f T B c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hT : 0 < T) (hU : ∀ v, f v ≤ U) (hB : U < B) :
    ∃ τ ∈ Ioc 0 T, ∃ u, u 0 = f ∧ LogSolution b γ u τ c C a A L ∧
      (τ < T → Reaches (u τ) B) := by
  obtain ⟨rates,flows,stops,hk,hw,ht,hc,hi⟩ := hs
  obtain ⟨φ,τ,u,hφ,hτ,hl,h,hu⟩ := extract hw hk hb hγ ht
  have hw' := fun n => hw (φ n)
  have he := h.initial (rates := rates ∘ φ) hw' (fun v => (hi v).comp hφ.tendsto_atTop)
  have hh := h.reaches hw' (hk.subseq hφ) hb hγ hl (fun n => hc (φ n))
  refine ⟨τ,⟨?_,hτ.2⟩,u,he,hu,hh⟩
  rcases hτ.1.eq_or_lt with hz|hp
  · subst τ
    have hn := hh hT
    rw [he] at hn
    exact (no_contact hB hU hn).elim
  exact hp

theorem Scheme.conservative (hs : Scheme b γ f T B c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hT : 0 < T) (hU : ∀ v, f v ≤ U) (hB : U < B) :
    ∃ τ ∈ Ioc 0 T, ∃ u, u 0 = f ∧ LogSolution b γ u τ c C a A L ∧
      (∀ t ∈ Icc 0 τ, SameMoments (u t) f) ∧
      (∀ q : ℝ → Velocity → ℝ, q 0 = f → Interior b γ q τ → EqOn q u (Icc 0 τ)) := by
  obtain ⟨τ,hτ,u,he,hu,_⟩ := hs.stopped hb hγ hT hU hB
  refine ⟨τ,hτ,u,he,hu,fun t ht => ?_,fun q hq hi _ ht =>
    compare_regular hi hu hb hγ (hq.trans he.symm) ht⟩
  rw [← he]
  exact LongTime.moments hu hb hγ ht

theorem Scheme.continuation (hs : Scheme b γ (u 0) T B c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hT : 0 < T) (hu : Classical b γ u T)
    (hU : ∀ r ∈ Icc 0 T, ∀ v, u r v ≤ U) (hB : U < B) :
    LogSolution b γ u T c C a A L := by
  obtain ⟨τ,hτ,q,he,hq,hc⟩ := hs.stopped hb hγ hT (hU 0 (left_mem_Icc.mpr hT.le)) hB
  exact (hu.no_stop hq hb hγ he.symm hτ.2 hU hB hc).2

end Appendix

end FengWangKac.Boltzmann
