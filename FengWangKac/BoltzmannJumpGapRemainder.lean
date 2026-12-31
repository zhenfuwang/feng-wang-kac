import FengWangKac.BoltzmannJumpGapCompare

/-! # A reversible cost for collisions missed by an angular and kinetic cutoff -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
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
variable {W' : Rate} {z : Event} {H H' : Event → ℝ} {J J' : Pair → ℝ}

def backRate (b : Angular) (γ δ R : ℝ) : Rate :=
  (isotropic (fun z => kernel b γ δ (z.1,-z.2))
    ((kernel_meas b γ δ).comp (measurable_fst.prodMk measurable_snd.neg))
    (fun _ => kernel_nonneg _ _ _ _)).below R

theorem backRate_eq (b : Angular) (γ δ R : ℝ) (z : Event) :
    backRate b γ δ R z = window b γ δ R (flipDirection z) := by
  rcases z with ⟨p,σ⟩
  simp only [backRate,PairLimit.window,Rate.below_eq,flipDirection,before,cutoff,isotropic,cosine]
  simp only [show (↑(-σ) : Velocity) = -(σ : Velocity) by rfl,inner_neg_right]

def unpaid (W W' : Rate) (M : ℝ) : Rate where
  value x := max 0 (1-M*(W x + W' x))
  measurable := measurable_const.max (measurable_const.sub
    (measurable_const.mul (W.measurable.add W'.measurable)))
  nonneg _ := le_max_left _ _
  reverse_eq x := by rw [W.reverse_eq,W'.reverse_eq]
  exchange_eq x := by rw [W.exchange_eq,W'.exchange_eq]

def fee (b : Angular) (γ δ R M : ℝ) :=
  unpaid (window b γ δ R) (backRate b γ δ R) M

theorem fee_bound_one (b : Angular) (γ δ R : ℝ) (hM : 0 ≤ M) (z : Event) :
    fee b γ δ R M z ≤ 1 := by
  exact max_le zero_le_one (sub_le_self _ (mul_nonneg hM (add_nonneg
    ((window b γ δ R).nonneg _) ((backRate b γ δ R).nonneg _))))

theorem fee_bounded (b : Angular) (γ δ R : ℝ) (hM : 0 ≤ M) :
    (fee b γ δ R M).pair.Bounded (surface.real univ) :=
  Rate.bounded_of_le surfaceBound (fee_bound_one b γ δ R hM)

theorem fee_covers (b : Angular) (γ δ R M : ℝ) (x : Event) :
    1 ≤ fee b γ δ R M x +
      M*(window b γ δ R x + window b γ δ R (flipDirection x)) := by
  rw [← backRate_eq,← sub_le_iff_le_add]
  exact le_max_right _ _

theorem fee_comparison (hb : b.Folded) (hγ : VerySoft γ) (hδ : δ ∈ Ioc (0:ℝ) (π/2))
    (R : ℝ) (hM : 0 ≤ M) (h : i ≠ j)
    (hi : Integrable F) (hp : ∀ᵐ V ∂volume, 0 ≤ F V) (hs : ExchangeableDensity F) :
    swing surfaceRate h F ≤ 2*(∫ V, ((fee b γ δ R M).particle h).frequency V * F V) +
      2*M*swing (window b γ δ R) h F := by
  obtain ⟨_,hw⟩ := bounded_window hb hγ hδ R
  have hu := fee_bounded b γ δ R hM
  exact (compare_swing hw hu h hi hs (fee_covers b γ δ R M)).trans
    (add_le_add (fee_bound hu h hi hp) le_rfl)

end Late
end FengWangKac.Boltzmann
