import FengWangKac.BoltzmannStaticTest

/-! # A finite menu of one-site tests with arbitrarily small Fisher and energy cost -/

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
open Continuation.Viscosity Continuation.Viscosity.Comparison
namespace Static
variable {x₀ y₀ w₀ z₀ H₁ P₀ D₁ Q₁ S₀ m₀ : ℝ} {k₁ : ℕ} {ξ η : Velocity → ℝ}

structure Menu (T : Finset (Velocity → ℝ)) : Prop where
  zero : (0 : Velocity → ℝ) ∈ T
  unit : ∀ ξ ∈ T, Comparison.UnitTest ξ

theorem bounded_tests (hε : 0 < ε) :
    ∃ N : ℕ, ∀ g, Density g → ∃ T : Finset (Velocity → ℝ),
      T.card ≤ N ∧ Menu T ∧ ∀ f I, Site f I 0 → ∃ ξ ∈ T,
      velocityL1 f g ≤ 2*ε*siteCost f I 0 + 2*(read f ξ - read g ξ) := by
  classical
  obtain ⟨s,hsub,hfin,hcov⟩ :=
    Metric.finite_approx_of_totallyBounded (sites_bounded (1/ε)) ε hε
  choose! G J ha hb he using fun z hz => hsub (show z ∈ s from hz)
  refine ⟨hfin.toFinset.card+1,fun g hg => ?_⟩
  let ψ := fun z => select (G z) g
  let T := insert (0 : Velocity → ℝ) (hfin.toFinset.image ψ)
  refine ⟨T,?_,⟨Finset.mem_insert_self _ _,?_⟩,?_⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
  · intro ξ hξ
    rcases Finset.mem_insert.mp hξ with rfl|hs
    · exact ⟨measurable_zero,fun v => ⟨le_rfl,zero_le_one⟩⟩
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hs
    exact select_test (ha z (hfin.mem_toFinset.mp hz)).density hg
  intro f I hf
  rw [distance_positiveMass hf.density hg]
  rcases le_total (1/ε) (siteCost f I 0) with hc|hc
  · refine ⟨0,Finset.mem_insert_self _ _,?_⟩
    have he₀ (f : Velocity → ℝ) : read f 0 = 0 := by simp [read]
    rw [he₀,he₀]
    linarith only [(positiveMass_range hf.density hg).2,(div_le_iff₀ hε).mp hc]
  have hx : Viscosity.embed f ∈ sites (1/ε) := ⟨f,I,hf,hc,rfl⟩
  obtain ⟨z,hz,hz'⟩ := Set.mem_iUnion₂.mp (hcov hx)
  refine ⟨ψ z,Finset.mem_insert_of_mem (Finset.mem_image_of_mem ψ
    (hfin.mem_toFinset.mpr hz)),?_⟩
  have hd := (ha z hz).density
  rw [Metric.mem_ball,he z hz,Viscosity.dist_embed hf.density.integrable hd.integrable] at hz'
  have hl := select_price hf.density hd hg
  unfold ψ
  linarith only [hl,hz',le_mul_of_one_le_right hε.le hf.one_le]

theorem tests (hg : Density g) (hε : 0 < ε) :
    ∃ T, Menu T ∧ ∀ f I, Site f I 0 → ∃ ξ ∈ T,
      velocityL1 f g ≤ 2*ε*siteCost f I 0 + 2*(read f ξ - read g ξ) := by
  obtain ⟨_,h⟩ := bounded_tests hε
  obtain ⟨T,_,ht⟩ := h g hg
  exact ⟨T,ht⟩

end Static
end Late
end FengWangKac.Boltzmann
