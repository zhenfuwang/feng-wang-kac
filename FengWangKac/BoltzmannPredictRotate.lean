import FengWangKac.BoltzmannPredictSection

/-! # Align a last revealed coordinate with the first-coordinate Fisher estimate -/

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
open ParticleFI ParticleFI.Marginal
variable {a₀ j₀ k₀ n₀ : ℕ} {i₀ i₁ : Fin m}
variable {e : Fin j₀ ⊕ Fin m ≃ Fin n}

def leadBlock (e : Fin (j₀+1) ⊕ Fin m ≃ Fin n) :=
  (Equiv.sumCongr (finRotate (j₀+1)).symm (Equiv.refl _)).trans e

theorem rotate_velocity (x : Configuration j₀) (v : Velocity) (i : Fin (j₀+1)) :
    insertVelocity 0 v x (finRotate _ i) = joinBlocks finSumFinEquiv (x,single v) i := by
  obtain ⟨z,rfl⟩ := (finSumFinEquiv (m := j₀) (n := 1)).surjective i
  rw [joinBlocks_apply]
  rcases z with k|k
  · have hh : finRotate (j₀+1) (finSumFinEquiv (.inl k)) = k.succ := finRotate_of_lt k.isLt
    rw [hh]
    simpa only [Fin.succAbove_zero] using insertVelocity_other 0 v x k
  · rw [Subsingleton.elim k 0]
    change insertVelocity 0 v x (finRotate (j₀+1) (Fin.last j₀)) = v
    rw [finRotate_last,insertVelocity_same]

theorem lead_join (d : Fin (j₀+1) ⊕ Fin m ≃ Fin n)
    (x : Configuration j₀) (v : Velocity) (z : Configuration m) :
    joinBlocks (leadBlock d) (insertVelocity 0 v x,z) =
      joinBlocks d (joinBlocks finSumFinEquiv (x,single v),z) := by
  funext k
  obtain ⟨i,rfl⟩ := d.surjective k
  rw [joinBlocks_apply d]
  have he : d i = leadBlock d ((Equiv.sumCongr (finRotate _) (Equiv.refl _)) i) := by
    cases i <;> simp [leadBlock]
  rw [he,joinBlocks_apply]
  rcases i with i | i
  · exact rotate_velocity x v i
  rfl

theorem any_left (h : ExchangeableDensity F) (e : Fin j₀ ⊕ Fin m ≃ Fin n) (hj : j₀ ≤ n) :
    leftMarginal (F ∘ joinBlocks e) =ᵐ[volume] marginalDensity hj F := by
  have he := Fintype.card_congr e
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at he
  have hr : m = n-j₀ := by omega
  subst m
  exact h.left_eq e (splitAt hj)

theorem selected_row (hs : ExchangeableDensity F)
    (d : Fin (j₀+1) ⊕ Fin m ≃ Fin n) (hj : j₀+1 ≤ n) :
    ∀ᵐ x ∂volume, ∀ᵐ v ∂volume, row (marginalDensity hj F) x v =
      leftMarginal (F ∘ joinBlocks d) (joinBlocks finSumFinEquiv (x,single v)) := by
  have he := (separateFirst_preserving j₀).quasiMeasurePreserving.ae
    (any_left hs (leadBlock d) hj).symm
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  filter_upwards [hx] with v hv
  refine hv.trans ?_
  change (∫ z, F (joinBlocks (leadBlock d) (insertVelocity 0 v x,z))) = _
  simp only [lead_join,leftMarginal,Function.comp_apply]

end Late
end FengWangKac.Boltzmann
