import FengWangKac.BoltzmannFourthWeights

/-! # Iteration of the conditional trial and entropy on one-label sections -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {hf : PositiveDensity f} {g₁ : Velocity → ℝ} {g₂ : Pair → ℝ}
variable {B₁ B₂ B₃ κ₀ : ℝ} {r₀ r₁ r₂ r₃ : ℝ}
variable {N m₀ k₀ j₀ l₀ : ℕ} {U₁ : Configuration 1 → ℝ}
variable {Q : Configuration m₀ → ℝ}
variable {g₁' : Velocity → ℝ} {g₂' : Pair → ℝ}

structure TrialLaw (W : Rate) (F : Configuration n → ℝ) (f : Velocity → ℝ) : Prop where
  count : 2 ≤ n
  symmetric : ExchangeableDensity F
  entropy : EntropyPair F (tensorDensity f)
  log : LogProduction W F f (label₀ count)

theorem trial_eq (W : Rate) (hn : 2 ≤ n) (he : ExchangeableDensity F)
    (hf : PositiveDensity f) (k : Fin n) : trial W f n F = 2 * production W F f k := by
  rw [trial,dif_pos hn,twice_production W hn he hf (labels_ne hn)]

theorem LogProduction.trial_law (h : LogProduction W F f k) (he : ExchangeableDensity F)
    (hp : EntropyPair F (tensorDensity f)) (hn : 2 ≤ n) :
    TrialLaw W F f := ⟨hn,he,hp,h.pair,marginal_integrable he h.first _⟩

namespace TrialLaw

theorem terms (h : TrialLaw W F f) : TrialTerms W F f h.count :=
  ⟨h.log.pair _ _ (labels_ne h.count),h.log.first⟩

theorem condition (h : TrialLaw W F f) (hf : PositiveDensity f)
    (e : Fin 1 ⊕ Fin m₀ ≃ Fin n) (hm : 2 ≤ m₀) :
    let J := F ∘ joinBlocks e
    ∀ᵐ x ∂volume, 0 < leftMarginal J x → TrialLaw W (conditional J x) f := by
  intro J
  have hp : ∀ᵐ x ∂volume, ∀ i j : Fin m₀, ∀ hij : i ≠ j,
      0 < leftMarginal J x → LogFinite W (conditional J x) f hij := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i ≠ j
    · filter_upwards [((h.log.pair _ _ (tail_ne e hij)).section_log (e := e) (i := i) (l := j)
        (hi := hij) h.entropy hf).2.2]
        with x hx _ using hx
    exact ae_of_all _ fun _ hne => (hij hne).elim
  filter_upwards [hp,h.symmetric.conditional_exchangeable e,(h.entropy.split hf e).chain_rule,
    (h.log.section_trial h.symmetric h.entropy hf h.count e hm).2.2] with x hx hs he ht h0
  exact ⟨hm,hs,he.1 h0,fun i j hij => hx i j hij h0,(ht h0).first⟩

theorem condition_trial (h : TrialLaw W F f) (hf : PositiveDensity f)
    (e : Fin 1 ⊕ Fin m₀ ≃ Fin n) (hm : 2 ≤ m₀) :
    let J := F ∘ joinBlocks e
    let g := fun x => leftMarginal J x * trial W f m₀ (conditional J x)
    Integrable g ∧ (∫ x, g x) = trial W f n F := by
  obtain ⟨hi,he,_⟩ := h.log.section_trial h.symmetric h.entropy hf h.count e hm
  exact ⟨hi,he.trans (trial_eq W h.count h.symmetric hf _).symm⟩

theorem condition_entropy (h : TrialLaw W F f) (hf : PositiveDensity f)
    (e : Fin 1 ⊕ Fin m₀ ≃ Fin n) :
    let J := F ∘ joinBlocks e
    let g := fun x => leftMarginal J x * totalEntropy (conditional J x) (tensorDensity f)
    Integrable g ∧ (∫ x, g x) = totalEntropy F (tensorDensity f) - blockD F f 1 := by
  intro J g
  have hn : 1 ≤ n := le_trans (by decide : 1 ≤ 2) h.count
  have hj := h.entropy.split hf e
  have hh : cost J (tensorDensity f) (tensorDensity f) =ᵐ[volume] g :=
    hj.chain_rule.mono fun _ hx => hx.2
  refine ⟨hj.cost_integrable.congr hh,?_⟩
  rw [← integral_congr_ae hh,hj.integral_cost,h.symmetric.left_entropy e hn f,
    blockD_eq hn,jointEntropyDensity_joinBlocks]
  exact congrArg (· - _) ((measurePreserving_joinBlocks e).integral_comp'
    (entropyDensity F (tensorDensity f)))

theorem condition_first (h : TrialLaw W F f) (hf : PositiveDensity f)
    (e : Fin 1 ⊕ Fin m₀ ≃ Fin n) (hm : 2 ≤ m₀) :
    let J := F ∘ joinBlocks e
    let g := fun x => leftMarginal J x * blockD (conditional J x) f 1
    Integrable g ∧ (∫ x, g x) = blockD F f 1 + pairExcess F f := by
  obtain ⟨hi,he⟩ := block_increment h.symmetric h.entropy hf e (show 1 ≤ m₀ by omega)
  refine ⟨hi,he.trans ?_⟩
  rw [pairExcess,show 1+1=2 by rfl]
  ring

end TrialLaw

end FengWangKac.Boltzmann
