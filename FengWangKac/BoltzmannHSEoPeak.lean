import FengWangKac.BoltzmannHSEoFast

/-! # Supercritical drift with a linear dissipation coefficient -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

/-- The negative power is strictly higher than the power multiplied by
the time-integrable center dissipation. The estimate is uniform under
addition of a new angular law and weakening of the kinetic singularity. -/
theorem peak (H : Balance γ₀ ν₀ σ k)
    (hp : σ*k < p) (hq : p < q) (hu : q < ν₀*k)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hY : 0 < Y) (K B : ℝ) :
    ∃ G > (0:ℝ), ∃ n : ℕ, 0 < n ∧ ∀ K' : ℝ, ∃ M ≥ (1:ℝ),
      ∀ ⦃b' : Angular⦄ ⦃γ c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄,
        Dominates b b' Y → VerySoft γ → γ₀ ≤ γ →
        LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
        Expected volume (fun w => f w^3) B → Fisher.information f ≤ K →
        Expected volume (Relaxation.weight n f) K' →
        ∀ v, (∀ w, f w ≤ f v) → M ≤ f v →
          softQ b' γ f v ≤ G*(1+Fisher.Center.diss b' γ f)*(f v)^(1+p) - (f v)^(1+q) := by
  obtain ⟨j,α,hs⟩ := choose_scales H hp hq hu
  obtain ⟨G,hG,M,hM,hm⟩ := moderate hs hb hY K B
  obtain ⟨n,hn,ha⟩ := fast hb hY H.soft hs.positive hs.below K B
  refine ⟨G,hG,n,hn,fun K' => ?_⟩
  obtain ⟨N,hN,h₁⟩ := ha K'
  refine ⟨max M N,hM.trans (le_max_left _ _),?_⟩
  intro b' γ c C a A L f ho hγ he hf hk hB hi hP v hv ht
  obtain ⟨ht₁,ht₂⟩ := max_le_iff.mp ht
  rcases le_total (bracket v) ((f v)^α) with hx|hx
  · exact hm ho hγ he hf hk hB hi v hv ht₁ hx
  have hd := Fisher.Center.diss_nonneg b' γ hf.density
  have h₀ := hf.density.pos v
  linarith only [h₁ ho hγ he hf hk hB hP v hv ht₂ hx,
    show 0 ≤ G*(1+Fisher.Center.diss b' γ f)*(f v)^(1+p) by positivity]


end FengWangKac.Boltzmann.Continuation.Partial
