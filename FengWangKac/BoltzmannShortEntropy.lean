import FengWangKac.BoltzmannLossLimit

/-! # The short-time entropy and integrated dissipation estimate for the full product law -/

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

theorem bounded_interval_limit {Y : ℕ → ℝ → ℝ} {X : ℝ → ℝ}
    (ht : 0 ≤ t) (hi : ∀ᶠ m in atTop, IntervalIntegrable (Y m) volume 0 t)
    (hb : ∀ᶠ m in atTop, ∀ r ∈ Ioc 0 t, ‖Y m r‖ ≤ B)
    (hl : ∀ r ∈ Ioc 0 t, Tendsto (fun m => Y m r) atTop (𝓝 (X r))) :
    IntervalIntegrable X volume 0 t ∧
      Tendsto (fun m => ∫ r in (0:ℝ)..t, Y m r) atTop (𝓝 (∫ r in (0:ℝ)..t, X r)) := by
  simp only [intervalIntegrable_iff_integrableOn_Ioc_of_le ht,intervalIntegral.integral_of_le ht]
    at hi ⊢
  let μ := volume.restrict (Ioc (0:ℝ) t)
  have hB : Integrable (fun _ => B) μ := integrableOn_const (by simp [Real.volume_Ioc])
  have hm : ∀ᶠ m in atTop, AEStronglyMeasurable (Y m) μ := hi.mono fun _ h => h.1
  have he : ∀ᵐ r ∂μ, Tendsto (fun m => Y m r) atTop (𝓝 (X r)) :=
    (ae_restrict_mem measurableSet_Ioc).mono hl
  have hd : ∀ᶠ m in atTop, ∀ᵐ r ∂μ, ‖Y m r‖ ≤ B :=
    hb.mono fun _ h => (ae_restrict_mem measurableSet_Ioc).mono h
  obtain ⟨k,hk⟩ := eventually_atTop.mp hm
  have hs : AEStronglyMeasurable X μ :=
    aestronglyMeasurable_of_tendsto_ae (f := fun m => Y (m+k)) atTop
      (fun m => hk _ (Nat.le_add_left k m)) (he.mono fun _ h => h.comp (tendsto_add_atTop_nat k))
  refine ⟨hB.mono' hs ?_,tendsto_integral_filter_of_dominated_convergence _ hm hd hB he⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact le_of_tendsto (hl r hr).norm (hb.mono fun _ h => h r hr)

namespace LogSlice

theorem thermal_balance (hf : LogSlice f c C a A L) (hn : 2 ≤ n)
    (hw : W.pair.Bounded K) (ht : 0 ≤ t) :
    let X := hf.datum.boundedFlow hn hw
    IntervalIntegrable (fun r => entropyLoss W (X r)) volume 0 t ∧
      thermalDrop (hf.datum.initial n) (X t) = ∫ r in (0:ℝ)..t, entropyLoss W (X r) := by
  intro X
  let p := fun m : ℕ => retained (lowEnergy m n) (tensorDensity f)
  let Y := fun (m : ℕ) (r : ℝ) =>
    p m * entropyLoss W ((particleForm hn hw).flow r (hf.datum.portion m n))
  have hp : ∀ᶠ m in atTop, 0 < p m := (hf.datum.retained_one hn).eventually
    (lt_mem_nhds zero_lt_one)
  have hi : ∀ᶠ m in atTop, IntervalIntegrable (Y m) volume 0 t := by
    filter_upwards [hp] with m hm
    have hx := hf.datum.portion_law hf.density hf.bounds hm
    exact (hx.thermal_balance (lowEnergy_sector m n) hn hw ht).1.const_mul _
  have hb : ∀ᶠ m in atTop, ∀ r ∈ Ioc 0 t, ‖Y m r‖ ≤ lossCap W n c C a A := by
    filter_upwards [hp] with m hm
    intro r hr
    exact (hf.barriers hn hw hr.1.le).scaled_loss hf.bounds hn hw hm (lowEnergy_sector m n)
      (hf.datum.bounded_portion hn hw hr.1.le hm)
  obtain ⟨hj,h₁⟩ := bounded_interval_limit (X := fun r => entropyLoss W (X r))
    ht hi hb (fun _ hr => hf.loss_limit hn hw hr.1.le)
  simp only [Y,intervalIntegral.integral_const_mul] at h₁
  exact ⟨hj,tendsto_nhds_unique (hf.drop_limit hn hw ht) h₁⟩

theorem short_entropy (hf : LogSlice f c C a A L) (hn : 2 ≤ n)
    (hw : W.pair.Bounded K) (hγ : VerySoft γ) (hb : b.Folded)
    (hd : ∀ z, W z ≤ full b γ z) (ht : t ∈ Icc 0 1) :
    let X := hf.datum.boundedFlow hn hw
    IntervalIntegrable (fun r => entropyLoss W (X r)) volume 0 t ∧
    normalizedEntropy (X t) (tensorDensity f) + (∫ r in (0:ℝ)..t, entropyLoss W (X r)) ≤
      shortConstant C a L b.betaTwo * t := by
  intro X
  obtain ⟨hi,he⟩ := hf.thermal_balance hn hw ht.1
  refine ⟨hi,?_⟩
  unfold X
  rw [← he]
  exact (hf.short_drop hn hw hγ hb hd ht).2

end LogSlice

end FengWangKac.Boltzmann
