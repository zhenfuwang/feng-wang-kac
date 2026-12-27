import FengWangKac.BoltzmannBoundedTests

/-! # Testing the full particle flow against bounded measurable functions -/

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

theorem bounded_product (hi : Integrable F) (hm : Measurable Φ) (hb : ∀ V, ‖Φ V‖ ≤ B) :
    Integrable (fun V => F V * Φ V) := by
  simpa only [mul_comm] using hi.bdd_mul hm.aestronglyMeasurable ⟨B,hb⟩

theorem restricted_expectation (hn : 2 ≤ n) (hi : Integrable (fun V => F V * Φ V)) :
    Tendsto (fun m : ℕ => expectation F ((lowEnergy m n).indicator Φ))
      atTop (𝓝 (expectation F Φ)) := by
  refine (retained_limit hn hi).congr fun m => integral_congr_ae ?_
  filter_upwards with V
  by_cases h : V ∈ lowEnergy m n <;> simp [h]

theorem GaussianDatum.bounded_evolution (hf : GaussianDatum f C a) (hn : 2 ≤ n)
    (hw : W.pair.Bounded K) (hm : Measurable Φ) (hb : ∀ V, ‖Φ V‖ ≤ B) (ht : 0 ≤ t) :
    let X := hf.boundedFlow hn hw
    expectation (X t) Φ = expectation (tensorDensity f) Φ +
      ∫ r in (0:ℝ)..t, expectation (X r) (master W Φ) := by
  intro X
  let G := fun m : ℕ => (lowEnergy m n).indicator Φ
  have hg (m) : MemLp (G m) 2 :=
    SectorObservable.l2 ⟨hm,B,fun V _ => (Real.norm_eq_abs _).symm.trans_le (hb V)⟩
      (lowEnergy_sector m n)
  let Y := fun m r => expectation (X r) (master W (G m))
  have hi (m) : IntervalIntegrable (Y m) volume 0 t :=
    (master_continuous hn hw (hf.initial n) (hg m)).intervalIntegrable _ _
  let T := fun V : Configuration n => profile C a V * master W Φ V
  have hT : Integrable T :=
    master_product hw (profile_integrable _ hf.decay) hm.aestronglyMeasurable hb
  have hu (m) (r) (hr : r ∈ Ioc (0:ℝ) t) : ‖Y m r‖ ≤ ∫ V, ‖T V‖ := by
    unfold Y G expectation
    rw [master_restrict]
    refine norm_integral_le_of_norm_le hT.norm ?_
    filter_upwards [(hf.bounded_law hn hw hr.1.le).bounds] with V hv
    simp only [T,X,norm_mul,Real.norm_of_nonneg hv.1,Real.norm_of_nonneg (hv.1.trans hv.2)]
    exact mul_le_mul hv.2 (norm_indicator_le_norm_self _ _) (norm_nonneg _) (hv.1.trans hv.2)
  have hl (r) (hr : r ∈ Ioc (0:ℝ) t) :
      Tendsto (fun m => Y m r) atTop (𝓝 (expectation (X r) (master W Φ))) := by
    simp only [Y,G,master_restrict]
    exact restricted_expectation hn (master_product hw
      (hf.bounded_law hn hw hr.1.le).integrable hm.aestronglyMeasurable hb)
  have h₁ := restricted_expectation hn
    (bounded_product (hf.bounded_law hn hw ht).integrable hm hb)
  have h₂ := restricted_expectation hn
    (bounded_product (tensorDensity_integrable (N := n) hf.integrable) hm hb)
  have h₃ := (bounded_interval_limit ht (Eventually.of_forall hi) (Eventually.of_forall hu) hl).2
  refine tendsto_nhds_unique h₁ ((h₂.add h₃).congr fun m => ?_)
  have he := master_weak hn hw (hf.initial n) (hg m) t
  have he₀ : (∫ V, G m V * hf.initial n V) = expectation (tensorDensity f) (G m) := by
    apply integral_congr_ae
    filter_upwards [hf.initial_ae n] with V hv
    rw [hv,mul_comm]
  rw [he₀] at he
  refine he.symm.trans ?_
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

end FengWangKac.Boltzmann
