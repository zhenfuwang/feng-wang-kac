import FengWangKac.BoltzmannPredictProfile
import FengWangKac.BoltzmannConditionalLog

/-! # Conditioning preserves the mean unweighted collision discrepancy -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {m : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
variable {I J B' : ℝ}
variable {ρ : Velocity → ℝ} {q₁ : Velocity → ℝ} {q₂ H : Pair → ℝ}
variable {hf : PositiveDensity f} {hg : PositiveDensity g}
variable {E : Type*} [MeasurableSpace E] {π₀ : Measure E}
variable {D₀ : Jump π₀} {y : E → ℝ} {U : E × Direction → ℝ} {P : Event → ℝ}

variable {l o : Fin m} {k₀ j₀ : Fin n} {r₀ : ℕ}

theorem swing_permute (W : Rate) (hs : ExchangeableDensity F) (h : i ≠ j)
    (perm : Equiv.Perm (Fin n)) :
    swing W h F = swing W (perm.injective.ne h) F := by
  rw [swing,swing,← (relabel_jump W h perm).integral_comp'
    (fun x => |(W.particle h).move F x|)]
  let J := W.particle (perm.injective.ne h)
  refine integral_congr_ae ?_
  filter_upwards [J.ae_first (hs perm),J.ae_target (hs perm)] with z hz ht
  have he : F (collide i j (z.1 ∘ perm) z.2) = F (J.target z) := by
    rw [collide_permute]
    rw [show J.target z = collide (perm i) (perm j) z.1 z.2 from W.particle_target _ _] at ht ⊢
    exact ht
  rw [show J.target z = nextState (perm i) (perm j) z from W.particle_target _ _] at he
  simp only [Jump.move,Rate.particle_target]
  exact congrArg₂ (fun a b => |a-b|) he hz

theorem swing_common (W : Rate) (hs : ExchangeableDensity F) (h : i ≠ j) (h' : k₀ ≠ j₀) :
    swing W h F = swing W h' F := by
  obtain ⟨perm,h₁,h₂⟩ := Sharp.Ghost.pair_permutation h h'
  simpa only [h₁,h₂] using swing_permute W hs h perm

theorem section_swing (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (e : Fin r₀ ⊕ Fin m ≃ Fin n) (h : l ≠ o) :
    let J := F ∘ joinBlocks e
    let B := fun x => leftMarginal J x * swing surfaceRate h (conditional J x)
    Integrable B ∧ (∫ x, B x) = swing surfaceRate (tail_ne e h) F := by
  intro J B
  let D := surfaceRate.particle h
  let E := surfaceRate.particle (tail_ne e h)
  let U := fun z => |E.move F z|
  let H := fun x z => |D.move (conditional J x) z|
  have hp := join_jump surfaceRate e h
  have hi : Integrable (U ∘ joinAttempt e) (volume.prod D.law) :=
    hp.integrable_comp_of_integrable ((Rate.bounded_particle _ surfaceBound).move
      hF.integrable_left).abs
  have hh : ∀ᵐ x ∂volume, ∀ᵐ z ∂D.law,
      U (joinAttempt e (x,z)) = leftMarginal J x * H x z := by
    filter_upwards [section_density hF hf e] with x hx
    have hs : ∀ᵐ Y ∂volume, J (x,Y) = leftMarginal J x * conditional J x Y := hx.2
    filter_upwards [D.ae_first hs,D.ae_target hs] with z hz ht
    have he : E.target (joinAttempt e (x,z)) = joinBlocks e (x,D.target z) :=
      target_join surfaceRate e x z h
    unfold U H Jump.move
    rw [he]
    change |J (x,D.target z) - J (x,z.1)| = _
    rw [ht,hz,← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ leftMarginal J x from hx.1)]
  obtain ⟨hv,he,_⟩ := weighted_sections (p := leftMarginal J) (H := H) hi hh
  exact ⟨hv,he.trans (hp.integral_comp' U)⟩

end Late
end FengWangKac.Boltzmann
