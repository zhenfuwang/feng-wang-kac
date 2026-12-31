import FengWangKac.BoltzmannRestartChoice
import FengWangKac.BoltzmannRestartEntropy

/-! # A positive-time comparison for the physical non-cutoff evolution -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Restart
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}

/-- A condition on independent samples from the reference solution alone.
The time variable in the integrals runs from zero to T-s. -/
structure Tails (W : Rate) (u : ℝ → Velocity → ℝ) (s T : ℝ)
    (size : ℕ → ℕ) (J : ℝ → ℝ) : Prop where
  clock : IntegrableOn J (Ioc 0 (T-s))
  nonneg : ∀ᵐ y ∂volume.restrict (Ioc 0 (T-s)), 0 ≤ J y
  finite : ∀ k : ℕ, 0 < k → ∀ᶠ n in atTop,
    IntegrableOn (price W u s J (k*size n) n) (Ioc 0 (T-s))
  tail : Affordable size (totalPrice W u s T J)

theorem starting_walk (h : P.Limit φ u) (hp : ∀ t ≥ 0, PositiveDensity (u t))
    (hs : 0 ≤ s) (ht : s ≤ T) (he : Tails (full b γ) u s T size J)
    (hsz : Tendsto size atTop atTop)
    (B₀ : ∀ n, Fluctuation.Terminal n) (j : ℕ → ℕ)
    (hj : Fast size (fun n => totalGap b γ u s T n (j n)))
    (hb : Fast size (fun n => ∫ V, tensorDensity (u T) V * (B₀ n).test V)) :
    Fast size (fun n => ∫ V, tensorDensity (u s) V * read P (B₀ n) T s (j n) V) := by
  let p := fun n t => walk P (B₀ n) (j n) u T (t+s)
  have hh : Fast size (fun n => p n (T-s)) := by
    intro k hk
    refine (hb k hk).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    unfold p
    rw [sub_add_cancel,final_walk hn P (B₀ n) (hp T (hs.trans ht)).integrable]
  have hu : Fast size (fun n => p n 0) := by
    refine propagate_fast (K := 0) (J := accumulated J) (T := T-s) (probeSeq := p)
      hsz ?_ (he.tail.add_fast hj) hh le_rfl (sub_nonneg.mpr ht)
    intro k hk
    filter_upwards [eventually_ge_atTop 2,he.finite k hk] with n hn hi
    simp only [mul_zero,zero_mul,add_zero]
    exact shifted_chain h hp hs ht hn (B₀ n) (j n) _ he.clock he.nonneg hi
  intro k hk
  refine (hu k hk).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [p,zero_add,walk,read,dif_pos hn,probe_eq _ _ _ (hp s hs).integrable]

def EntropyAt (Y : ∀ n, State n) (g : Velocity → ℝ) (size : ℕ → ℕ) :=
  ∃ K : ℝ, ∀ᶠ n in atTop, EntropyPair (Y n) (tensorDensity g) ∧
    totalEntropy (Y n) (tensorDensity g) ≤ K * size n

theorem restart (h : P.Limit φ u) (hf : LogSlice f c C a A L)
    (hp : ∀ t ≥ 0, PositiveDensity (u t)) (hs : 0 ≤ s) (ht : s ≤ T)
    (he : Tails (full b γ) u s T size J) (hsz : Tendsto size atTop atTop)
    (hd : EntropyAt (fun n => particles hf P.base.folded P.soft n s) (u s) size)
    (B₀ : ∀ n, Fluctuation.Terminal n)
    (hb : Fast size (fun n => ∫ V, tensorDensity (u T) V * (B₀ n).test V)) :
    Tendsto (fun n => ⟪particles hf P.base.folded P.soft n T,(B₀ n).test⟫_ℝ) atTop (𝓝 0) := by
  obtain ⟨j,hj,hj'⟩ := select h hf B₀ hs ht size
  obtain ⟨K,hK⟩ := hd
  have hq := starting_walk h hp hs ht he hsz B₀ j hj hb
  have hu := change_law (U := fun n => particles hf P.base.folded P.soft n s)
    hsz K ((hK.and (eventually_ge_atTop 2)).mono fun n hn =>
      ⟨hn.1.1,read_subunit P (B₀ n) (j n) hn.2 ht,hn.1.2⟩) hq
  simpa only [sub_sub_cancel,sub_zero] using hu.sub hj'

end Continuation.Fluctuation.Restart
end FengWangKac.Boltzmann
