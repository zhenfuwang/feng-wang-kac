import FengWangKac.BoltzmannLeftPeakTypeII
import FengWangKac.BoltzmannLogPeakTerm

/-! # Divergent increments of the truncated critical time integral -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LeftPeak
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}

open LogPeak

variable {W₀ : ℝ → ℝ}

theorem clipped_step (ha : 0 < A) (hm : Measurable W₀) (hw : ∀ y, 0 < W₀ y)
    (hK : 0 < K) (hn : s ≤ T-K/(increasing A)^n)
    (hu : ∀ᵐ y ∂volume.restrict (Ioo (T-K/(increasing A)^n) T),
      (increasing A)^(n+1) ≤ (W₀ y)^A) :
    K*(increasing A-1) ≤ (∫ y in Ioc s T, trunc A W₀ (n+1) y) -
      (∫ y in Ioc s T, trunc A W₀ n y) := by
  have hp := increasing_gt ha
  have hq := one_pos.trans hp
  have h₀ := trunc_int hm hw A s T n
  have h₁ := trunc_int hm hw A s T (n+1)
  let F := fun y => trunc A W₀ (n+1) y-trunc A W₀ n y
  let τ := T-K/(increasing A)^n
  have hs : Ioo τ T ⊆ Ioc s T := fun _ hy => ⟨hn.trans_lt hy.1,hy.2.le⟩
  have hi : IntegrableOn F (Ioc s T) := h₁.sub h₀
  have he : ∀ y, 0 ≤ F y := by
    intro y
    exact sub_nonneg.mpr (min_le_min le_rfl (pow_le_pow_right₀ hp.le (Nat.le_succ n)))
  rw [← integral_sub h₁ h₀]
  refine le_trans ?_ (setIntegral_mono_set (s := Ioo τ T) hi (ae_of_all _ he) (Eventually.of_forall hs))
  have hv : IntegrableOn (fun _ : ℝ => (increasing A)^(n+1)-(increasing A)^n) (Ioo τ T) :=
    integrable_const _
  refine le_trans ?_ (integral_mono_ae hv (hi.mono_set hs) ?_)
  · rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo_of_le
      (show τ ≤ T from sub_le_self _ (by positivity)),show T-τ = K/(increasing A)^n by
        unfold τ; ring,pow_succ]
    apply le_of_eq
    field_simp
  filter_upwards [hu] with y hy
  unfold trunc
  rw [min_eq_right hy]
  exact sub_le_sub_left (min_le_right _ _) _

theorem increments (ha : 0 < A) (ht : s < T) (h : TypeII u A T)
    (hm : Measurable W₀) (hw : ∀ y, 0 < W₀ y)
    (hu : ∀ᵐ y ∂volume.restrict (Ioc s T), ∀ᵐ v, u y v ≤ W₀ y) :
    Tendsto (fun n : ℕ => (∫ y in Ioc s T, trunc A W₀ (n+1) y) -
      (∫ y in Ioc s T, trunc A W₀ n y)) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro M
  have hp := increasing_gt ha
  have hq := one_pos.trans hp
  let K := (|M|+1)/(increasing A-1)
  have hd := sub_pos.mpr hp
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨d,hd',hh⟩ := h (K*increasing A) (mul_pos hK hq)
  have he : Tendsto (fun n : ℕ => K/(increasing A)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hp)
  filter_upwards [he.eventually (gt_mem_nhds (lt_min hd' (sub_pos.mpr ht)))] with n hn
  have h₀ : s ≤ T-K/(increasing A)^n := by linarith only [(lt_min_iff.mp hn).2]
  refine le_trans (b := K*(increasing A-1)) ?_ (clipped_step ha hm hw hK h₀ ?_)
  · rw [show K*(increasing A-1) = |M|+1 from div_mul_cancel₀ _ hd.ne']
    exact (le_abs_self _).trans (le_add_of_nonneg_right one_pos.le)
  have hs : Ioo (T-K/(increasing A)^n) T ⊆ Ioc s T := fun _ hy => ⟨h₀.trans_lt hy.1,hy.2.le⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae_restrict_of_subset hs hu] with y hy hy'
  have hh' := hh y ⟨by linarith only [(lt_min_iff.mp hn).1,hy.1],hy.2⟩ _ (hw y) hy'
  have hx : T-y ≤ K/(increasing A)^n := by linarith only [hy.1]
  have hz := hh'.trans_le (mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg (hw y).le _))
  rw [div_mul_eq_mul_div K ((increasing A)^n),lt_div_iff₀ (by positivity),mul_assoc] at hz
  rw [pow_succ,mul_comm]
  exact (lt_of_mul_lt_mul_left hz hK.le).le

theorem slope {F : ℕ → ℝ} (hp : ∀ n, 0 ≤ F n)
    (h : Tendsto (fun n => F (n+1)-F n) atTop atTop) :
    Tendsto (fun n => F n/(n:ℝ)) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro M
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (eventually_ge_atTop (2*|M|)))
  have hh : ∀ n ≥ N, 2*|M| *((n:ℝ)-N) ≤ F n := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => simpa using hp N
    | succ k hk ih =>
      push_cast
      have hu : 2*|M| ≤ F (k+1)-F k := hN k hk
      linarith only [ih,hu]
  filter_upwards [eventually_ge_atTop (2*N+1)] with n hn
  have hm : 2*(N:ℝ)+1 ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  refine (le_div_iff₀ hn').mpr (le_trans ?_ (hh n (by omega)))
  have he : (n:ℝ) ≤ 2*((n:ℝ)-N) := by linarith
  exact ((mul_le_mul_of_nonneg_right (le_abs_self M) hn'.le).trans
    (mul_le_mul_of_nonneg_left he (abs_nonneg _))).trans_eq (by ring)

theorem divergence (ha : 0 < A) (ht : s < T) (h : TypeII u A T)
    (hm : Measurable W₀) (hw : ∀ y, 0 < W₀ y)
    (hu : ∀ᵐ y ∂volume.restrict (Ioc s T), ∀ᵐ v, u y v ≤ W₀ y) :
    Tendsto (fun n : ℕ => (∫ y in Ioc s T, trunc A W₀ n y)/(n:ℝ)) atTop atTop := by
  refine slope ?_ (increments ha ht h hm hw hu)
  intro n
  have hp := one_pos.trans (increasing_gt ha)
  exact integral_nonneg fun y => le_min (Real.rpow_nonneg (hw y).le _) (by positivity)

end LeftPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
