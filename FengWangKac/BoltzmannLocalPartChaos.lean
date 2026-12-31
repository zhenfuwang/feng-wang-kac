import FengWangKac.BoltzmannLocalPartPower

/-! # Removing a power singularity from the two-velocity tail criterion -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.LocalPart
open JointEntropyPair Sharp Sums InformationTheory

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
open Sharp.Rosenthal Restart Dissipative
open Finset Screen Separation
variable {q₀ : Velocity → ℝ}
variable {K₁ : Pair → ℝ}
variable {K₀ : Pair → ℝ} {e₀ : ℕ → ℝ → ℝ}
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}
variable {D₀ H : Event → ℝ} {G₀ : Pair → ℝ} {e : Event} {Y₀ : Attempt n}

theorem Control.split (hc : Control W g r α M K L R) (hg : PositiveDensity g)
    (hm : Measurable g) (hi : PairIntegrable W g) (hn : 2 ≤ n) (hr : radius n ≤ r)
    (hα : 1 ≤ α) (hu : α < 3/2) (hsq : SquareAt (W.far r) g R)
    (ht : R * tailAt (W.far r) g R n ≤ A) :
    Separation.Split W g n (saving α) R A := by
  have hα' := zero_le_one.trans hα
  have hM := (hg.pos 0).le.trans (hc.cap 0)
  have h : Bounds W hg n r α (volumePrice M) L R :=
    ⟨volumePrice_one hM,hr,hc.level (by omega) hα',hc.correction,
      close_mean hg hc.cap n,hc.second hg hm hα hu⟩
  exact h.split hn hα' hm hi hc.positive (hc.quadratic _ (radius_pos (by omega)) hr) hsq ht

/-- Only speeds above a fixed positive radius enter the square-tail test.
The constants in the local pointwise bounds may vary with time. -/
structure Estimates (W : Rate) (u : ℝ → Velocity → ℝ) (s T r α : ℝ)
    (J : ℝ → ℝ) (e₀ : ℕ → ℝ → ℝ) : Prop where
  positive : 0 < r
  lower : 1 ≤ α
  upper : α < 3/2
  finite : IntegrableOn J (Ioc 0 (T-s))
  nonneg : ∀ t, 0 ≤ J t
  error : ∀ n, IntegrableOn (e₀ n) (Ioc 0 (T-s))
  cost : ∀ n t, 0 ≤ e₀ n t
  small : Fast logSize (fun n => accumulated (e₀ n) (T-s))
  local_bound : ∀ᵐ t ∂volume.restrict (Ioc 0 (T-s)),
    ∃ M K L, Control W (u (t+s)) r α M K L (J t)
  square : ∀ᵐ t ∂volume.restrict (Ioc 0 (T-s)), SquareAt (W.far r) (u (t+s)) (J t)
  tail : ∀ᶠ n in atTop, ∀ᵐ t ∂volume.restrict (Ioc 0 (T-s)),
    J t * tailAt (W.far r) (u (t+s)) (J t) n ≤ e₀ n t

theorem Estimates.implies (he : Estimates (full b γ) u s T r α J e₀)
    (h : P.Limit φ u) (hp : ∀ t ≥ 0, PositiveDensity (u t)) (hs : 0 ≤ s) :
    Separation.Bound (full b γ) u s T (saving α) J e₀ := by
  refine ⟨saving_pos he.upper,he.finite,he.nonneg,he.error,he.cost,he.small,?_⟩
  filter_upwards [eventually_ge_atTop 2,radius_small he.positive,he.tail] with n hn hn' htail
  filter_upwards [he.local_bound,he.square,htail,ae_restrict_mem measurableSet_Ioc]
    with t ht hsq ht' hy
  have ht₀ := add_nonneg hy.1.le hs
  obtain ⟨M,K,L,hc⟩ := ht
  exact hc.split (hp _ ht₀) (h.density _ ht₀).measurable (pair_finite h ht₀) hn hn'
    he.lower he.upper hsq ht'

def Criterion (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ s T : ℝ, 0 < s → s < T → ∃ r α J e₀, Estimates (full b γ) u s T r α J e₀

open LongTime Partial.Smoothing

theorem chaos (h : P.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (he : Criterion b γ (version P φ)) :
    UniformChaos (particles hf.slice hb.folded hγ) u := by
  refine Separation.chaos h hf hb hγ ?_
  intro s T hs ht
  obtain ⟨r,α,J,e₀,hJ⟩ := he s T hs ht
  exact ⟨saving α,J,e₀,hJ.implies (version_limit h) (fun _ h₀ => version_density h h₀) hs.le⟩

end Continuation.Fluctuation.LocalPart
end FengWangKac.Boltzmann
