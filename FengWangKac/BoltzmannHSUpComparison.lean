import FengWangKac.BoltzmannHSUpCriterion

/-! # L¹ convergence of the entire scheme on the strong lifespan -/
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

variable {Λ : ℝ}
variable {W : ℝ → ℝ} {paths : ℕ → ℝ → Velocity → ℝ}
variable {H J : ℝ → ℝ} {d₁ d₂ P₀ : ℝ} {E : Set ℝ}
variable {t : ℝ}
variable {fees : ℕ → ℝ → ℝ} {F : Finset ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
open Viscosity

theorem scheme_distance (S : Scheme b γ f) (hu : Path b γ u T M) (hi : u 0 = f)
    (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, velocityL1 (S.path n t) (u t) < δ := by
  let P := |mixedPrice b γ M| + 1
  have hP : mixedPrice b γ M < P := (le_abs_self _).trans_lt (lt_add_one _)
  have hP' : 0 < P := by unfold P; positivity
  have hT := hu.time
  let z := (T+1)*exp (P*T)
  have hz : 0 < z := by unfold z; positivity
  have he := (S.mixed_limit M).eventually (gt_mem_nhds hP)
  filter_upwards [he,S.comparison le_rfl hu (div_pos hδ hz)] with n hn h t ht
  have h₀ := h t ht
  rw [S.initial,hi,distance_zero_of_ae (EventuallyEq.refl _ _),zero_add,zero_add] at h₀
  refine h₀.trans_lt ?_
  calc
    _ ≤ (δ/z * t) * exp (P*T) := by
      have ha := ht.1
      have hb : mixedPrice (S.law n) γ M ≤ P := le_of_lt hn
      have hc := ht.2
      gcongr
    _ < (δ/z * (T+1)) * exp (P*T) := by
      have hT' := ht.2.trans_lt (lt_add_one T)
      gcongr
    _ = δ := by rw [mul_assoc,show (T+1)*exp (P*T) = z from rfl,div_mul_cancel₀ _ hz.ne']

theorem scheme_tendsto (S : Scheme b γ f) (hu : LogSolution b γ u T c C a A L)
    (hi : u 0 = f) (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => velocityL1 (S.path n t) (u t)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall
    (fun _ => ha.trans_le (velocityL1_nonneg _ _)),fun δ hδ => ?_⟩
  exact (scheme_distance S (regular_path hu S.base.folded S.soft) hi hδ).mono fun _ hn => hn _ ht

theorem scheme_transfer (S : Scheme b γ f) (hu : LogSolution b γ u T c C a A L)
    (hi : u 0 = f) (ht : t ∈ Icc 0 T)
    (he : ∃ᶠ n in atTop, ∀ v, S.path n t v ≤ M) : ∀ v, u t v ≤ M := by
  obtain ⟨φ,hφ,h⟩ := frequently_iff_seq_forall.mp he
  obtain ⟨ψ,_,he⟩ := extract_ae (seq := fun n => S.path (φ n) t)
    (fun n => (S.positive (φ n) ht.1).integrable) (hu.slice _ ht).density.integrable
    ((scheme_tendsto S hu hi ht).comp hφ)
  exact continuous_le_of_ae (hu.slice _ ht).continuous (he.mono fun v hv =>
    le_of_tendsto' hv fun n => h (ψ n) v)

end FengWangKac.Boltzmann.Continuation.Partial
