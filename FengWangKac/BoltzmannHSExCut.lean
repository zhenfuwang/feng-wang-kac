import FengWangKac.BoltzmannHSExExpectation

/-! # Reflected weak formulation for the truncated exponential production -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Exponential
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a a₀ A L B K M R T r s d δ ε τ γ l D ν₀ Λ α : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}

def bundle (N : ℕ) (a : ℝ) (W : Rate) (f : Velocity → ℝ) (e : Event) :=
  ∑ k ∈ Finset.range (N+1), term (k+2) a * priced k W f e

def cutoffRate (N : ℕ) (a : ℝ) (W : Rate) (f : Velocity → ℝ) :=
  ∑ k ∈ Finset.range (N+1), term (k+2) a * (∫ v, power (k+2) v * Q W f f v)

def production (N : ℕ) (a : ℝ) (b : Angular) (γ : ℝ) (f : Velocity → ℝ) :=
  ∑ k ∈ Finset.range (N+1), term (k+2) a * rate b γ (k+2) f

theorem bundle_integral (hf : LogSlice f c C a₀ A L) (he : GoodCut b ε)
    (hγ : VerySoft γ) (N : ℕ) (a : ℝ) :
    Integrable (bundle N a (cutoff b γ ε) f) events ∧
    4 * cutoffRate N a (cutoff b γ ε) f =
      2 * ∫ e, bundle N a (cutoff b γ ε) f e ∂events := by
  have hi (k : ℕ) (_hk : k ∈ Finset.range (N+1)) :=
    (rate_integral k hf he hγ).1.const_mul (term (k+2) a)
  refine ⟨integrable_finset_sum _ hi,?_⟩
  unfold cutoffRate bundle
  rw [integral_finset_sum _ hi,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_const_mul,(rate_integral k hf he hγ).2]
  ring

theorem bundle_reflected {W : Rate} (hw : Axial W) (N : ℕ) (a : ℝ)
    (f : Velocity → ℝ) (p : Pair) (σ : Direction) :
    bundle N a W f (p,σ) + bundle N a W f (p,mirror (incoming p) σ) =
      product f f p * (W (p,σ) * change N a p σ) := by
  unfold bundle change
  rw [← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_add,reflected_rate k hw]
  ring

theorem bundle_bound (hf : PositiveDensity f) (he : GoodCut b ε)
    (hγ : VerySoft γ) (N : ℕ) (ha : 0 ≤ a) (p : Pair) (σ : Direction) :
    bundle N a (cutoff b γ ε) f (p,σ) +
      bundle N a (cutoff b γ ε) f (p,mirror (incoming p) σ) ≤
        (portion b γ ε).indicator (majorant N a γ f b) (p,σ) := by
  rw [bundle_reflected (he.part hγ).axial]
  have hr := LongTime.portion_rate he γ (fun x => change N a x.1 x.2) (p,σ)
  dsimp only at hr
  rw [← hr]
  by_cases hx : (p,σ) ∈ portion b γ ε
  · rw [indicator_of_mem hx,indicator_of_mem hx]
    exact pair_bound hf hγ ha b N p σ
  rw [indicator_of_notMem hx,indicator_of_notMem hx,mul_zero,mul_zero]

theorem cutoffRate_bound (hf : LogSlice f c C a₀ A L) (he : GoodCut b ε)
    (hγ : VerySoft γ) (ha : 0 ≤ a) (hi : Integrable (majorant N a γ f b) events) :
    4 * cutoffRate N a (cutoff b γ ε) f ≤
      ∫ e in portion b γ ε, majorant N a γ f b e ∂events := by
  obtain ⟨hj,hq⟩ := bundle_integral hf he hγ N a
  have hm := (Relaxation.cover he.folded γ).measurableSet ε
  rw [← integral_indicator hm,hq]
  exact Relaxation.reflection hj (hi.indicator hm) (bundle_bound hf.density he hγ N ha)

theorem production_bound (hf : LogSlice f c C a₀ A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hB : Expected volume (fun w => f w^3) B) (N : ℕ) (ha : 0 ≤ a) :
    production N a b γ f ≤ a^2 * b.betaTwo * pressure N a γ f B * reserve N a f := by
  have hm := majorant_expectation hf hγ hB b N ha
  have hi := (Relaxation.cover hb γ).integral_tendsto_of_countably_generated hm.integrable
  have hl : Tendsto (fun ε => cutoffRate N a (cutoff b γ ε) f) (𝓝[>] (0:ℝ))
      (𝓝 (production N a b γ f)) :=
    tendsto_finset_sum _ fun k _ => (power_cut_limit (k+2) hf hb hγ).const_mul _
  have hh := le_of_tendsto_of_tendsto (hl.const_mul 4) hi
    ((eventually_good_cut hb).mono fun _ h => cutoffRate_bound hf h hγ ha hm.integrable)
  exact le_of_mul_le_mul_left (hh.trans hm.le) (by norm_num : (0:ℝ) < 4)

end FengWangKac.Boltzmann.Continuation.Exponential
