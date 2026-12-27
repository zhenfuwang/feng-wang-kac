import FengWangKac.BoltzmannPacketCostBound

/-! # Ordinary integrals of the gain coefficient on shrinking time intervals -/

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
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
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
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}
open Uniformization
variable {k₁ k₂ k₃ D₁ D₂ D₃ Q₀ P₀ γ₀ A₅ A₆ L₅ L₆ M₅ M₆ : ℝ}
variable {π₀' : Measure Pair} {m₀ : ℝ → ℝ} {S₃ S₄ : Set Pair}
variable {F₁ F₂ : Pair → ℝ} {v₁ v₂ : Velocity} {P' : Set Velocity}
variable {d₁ d₂ d₃ Q₁ Q₂ : ℝ}

open Tilt

structure BoundedReference (u : ℝ → Velocity → ℝ) (T c A B : ℝ) : Prop
    extends ShortReference u T c A where
  measurable : Measurable (Function.uncurry (freeze u T))
  bound : ∀ t ∈ Icc 0 T, ∀ v, ‖u t v‖ ≤ B

theorem BoundedReference.slice_meas (hs : BoundedReference u T c A B) (ht : t ∈ Icc 0 T) :
    Measurable (u t) := by
  rw [← freeze_eq u ht]
  exact hs.measurable.comp measurable_prodMk_left

theorem BoundedReference.real_cost (hs : BoundedReference u T c A B) (hw : W.pair.Bounded L)
    (hR : 0 ≤ R) (ht : t ∈ Icc 0 T) :
    information W (u t) R = ENNReal.ofReal (gainInformation W (u t) R) ∧
    gainInformation W (u t) R ≤ compactPrice L B c A R :=
  compact_reference_cost hw hs.toShortReference (hs.slice_meas ht) (hs.bound _ ht) hR ht

theorem BoundedReference.cost_int (hs : BoundedReference u T c A B) (hw : W.pair.Bounded L)
    (hR : 0 ≤ R) :
    IntegrableOn (fun t => gainInformation W (u t) R) (Icc (0:ℝ) T) := by
  have hm : Measurable (fun t => gainInformation W (freeze u T t) R) :=
    (measurable_time_quotient W hs.measurable R).stronglyMeasurable.integral_prod_right'.measurable
  have hm' : AEStronglyMeasurable (fun t => gainInformation W (u t) R)
      (volume.restrict (Icc (0:ℝ) T)) := by
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [freeze_eq u ht]
  refine (integrableOn_const (C := compactPrice L B c A R) isCompact_Icc.measure_lt_top.ne).mono'
    hm' ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_of_nonneg (gainInformation_nonneg W (hs.density t ht) R)]
  exact (hs.real_cost hw hR ht).2

def OrdinaryObstruction (W : Rate) (u : ℝ → Velocity → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, let R := scale j
    (∀ t ∈ costInterval R, c*R^6/t ≤ gainInformation W (u t) (3*R)) ∧
    IntegrableOn (fun t => gainInformation W (u t) (3*R)) (costInterval R) ∧
    8*c*R^8 ≤ ∫ t in costInterval R, gainInformation W (u t) (3*R)

theorem CostObstruction.ordinary (h : CostObstruction W u) (hw : W.pair.Bounded L)
    (hs : BoundedReference u T c A B) (ht : 0 < T) : OrdinaryObstruction W u := by
  obtain ⟨d,hd,hy⟩ := h
  refine ⟨d,hd,?_⟩
  filter_upwards [hy,scale_top.eventually (time_contained ht)] with j hj hu
  let R := scale j
  have hr : 0 ≤ 3*R := mul_nonneg (by norm_num) (scale_pos j).le
  have hsub : costInterval R ⊆ Icc 0 T := fun _ h => hu _ (cost_subset R h)
  have hi := (hs.cost_int hw hr).mono_set hsub
  have h₁ (t) (ht : t ∈ costInterval R) : d*R^6/t ≤ gainInformation W (u t) (3*R) := by
    have he := hj.1 t ht
    rw [(hs.real_cost hw hr (hsub ht)).1] at he
    exact (ENNReal.ofReal_le_ofReal_iff (gainInformation_nonneg W (hs.density t (hsub ht)) _)).mp he
  refine ⟨h₁,hi,?_⟩
  rw [← cost_integral]
  exact setIntegral_mono_on (cost_integrable _ _) hi measurableSet_Icc h₁

end Packets

end FengWangKac.Boltzmann
