import FengWangKac.BoltzmannHSUlWeak
import FengWangKac.BoltzmannHSUjSelection

/-! # Recurrent bounded slices in the supercritical approximation -/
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
theorem Drift.late (h : Drift b γ p q G M f) (hq : p < q) (hX : 0 < X)
    (hM : M ≤ X) (hG : G+1 ≤ X^(q-p)) : Late.Drift b γ p X G f := by
  intro v hv hh
  have hr := hG.trans (Real.rpow_le_rpow hX.le hh (sub_nonneg.mpr hq.le))
  have hx := hX.trans_le hh
  have hi := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (f v)^(1+p))
  rw [← Real.rpow_add hx,show q-p+(1+p) = 1+q by ring] at hi
  linarith only [hi,h v hv (hM.trans hh)]

theorem uniform_recurrence (H : Balance γ₀ ν₀ σ k)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hY : 0 < Y) (f : Velocity → ℝ) :
    ∃ X > (0:ℝ), ∃ r > (0:ℝ), ∀ ⦃b' : Angular⦄ ⦃γ Λ T c C a A L : ℝ⦄
      ⦃u : ℝ → Velocity → ℝ⦄, Dominates b b' Y → VerySoft γ → γ₀ ≤ γ →
      Fisher.SphereGap (unfolded b') Λ → γ^2 ≤ 4*Λ →
      LogSolution b' γ u T c C a A L → u 0 = f →
      ∀ τ ≥ 0, τ+r ≤ T → ∃ s ∈ Ioc τ T, ∀ v, u s v ≤ X := by
  obtain ⟨p,hp,hu⟩ := exists_between H.ratio
  obtain ⟨q,hq,hq'⟩ := exists_between hu
  have hp' := (mul_pos H.positive H.exponent).trans hp
  obtain ⟨G,hG,M,hM,hd⟩ := drift H hp hq hq' hb hY f
  obtain ⟨X,hX,hX'⟩ := ((eventually_ge_atTop M).and
    ((tendsto_rpow_atTop (sub_pos.mpr hq)).eventually (eventually_ge_atTop (G+1)))).exists
  have hx := one_pos.trans_le (hM.trans hX)
  refine ⟨X,hx,_,Late.width_pos hp' hx hG f,?_⟩
  intro b' γ Λ T c C a A L u ho hγ he hg hs hu hi τ hτ hT
  obtain ⟨_,_,_,_,hb'⟩ := ho.power
  have hh := hd ho hγ he hg hs hu hi
  rw [← hi] at hT
  exact Late.selection hu hb' hγ hg hs hp' hx hG
    (fun t ht => (hh t ht).late hq hx hX hX') hτ hT

theorem scheme_recurrence (H : Balance γ ν₀ σ k)
    (hb : PowerAngles b β ν₀ (π/2) l D) (S : Viscosity.Scheme b γ f) :
    ∃ X > (0:ℝ), ∃ r > (0:ℝ), ∀ n : ℕ, ∀ τ ≥ 0,
      ∃ s ∈ Ioc τ (τ+r), ∀ v, S.path n s v ≤ X := by
  obtain ⟨X,hX,r,hr,hh⟩ := uniform_recurrence H hb
    (add_pos b.second_pos S.extra.second_pos) f
  refine ⟨X,hX,r,hr,fun n τ hτ => ?_⟩
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n (τ+r) (by positivity)
  exact hh (Dominates.of_scheme S n) (S.kinetic n)
    (Viscosity.exponent_range S.below n).1.le (S.gap n)
    (Viscosity.Scheme.square γ n) hu (S.initial n) τ hτ le_rfl

end FengWangKac.Boltzmann.Continuation.Partial
