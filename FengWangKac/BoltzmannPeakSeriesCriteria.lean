import FengWangKac.BoltzmannPeakSeriesAsymptotic

/-! # The enhanced logarithmic test for continuation and time-uniform entropic chaos -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace PeakSeries
open Appendix.Regularized LocalMass LocalMass.Interior LocalMass.Kato
open Fisher Fisher.LocalCap
open Higher (basis)
open LogPeak MassTime
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ p q G z₁ z₂ : ℝ} {X₀ : ℕ → Velocity} {V₀ : ℕ → ℝ}

open Partial

/-- The truncation indices need only form an unbounded subsequence.
Both the interval and the constant may vary with T. -/
def LogTest (u : ℝ → Velocity → ℝ) (A T : ℝ) : Prop :=
  ∃ s ∈ Ico (0:ℝ) T, ∃ M : ℝ, ∃ᶠ n : ℕ in atTop,
    accumulated u A s T n ≤ M*(n:ℝ)^(2-A)

theorem regular_log (hl : S.Limit φ u) (hA : A ∈ Ioo (0:ℝ) 1)
    (ht : 0 < T) (h : LocallyBounded u T) : LogTest u A T := by
  obtain ⟨d,hd,M,_,hh⟩ := h
  let H := max 1 M
  have hH : 0 < H := one_pos.trans_le (le_max_left _ _)
  let s := max 0 (T-d/2)
  have hs : s < T := max_lt ht (sub_lt_self _ (half_pos hd))
  have hi : IntegrableOn (fun _ : ℝ => H^A) (Ioc s T) := integrable_const _
  let C := (T-s)*H^A
  have hc : 0 < C := mul_pos (sub_pos.mpr hs) (by positivity)
  refine ⟨s,⟨le_max_left _ _,hs⟩,C,Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine le_trans ?_ (le_mul_of_one_le_right hc.le
    (Real.one_le_rpow hn' (by linarith only [hA.2] : 0 ≤ 2-A)))
  have he : C = ∫ _ in Ioc s T, H^A := by
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hs.le]
  rw [he]
  refine integral_mono_ae (clipped_int hl hA.1 n s T) hi ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have hm : y ∈ ball T d := by
    rw [mem_ball,dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hy.2)]
    linarith only [hd,(max_lt_iff.mp hy.1).2]
  have hx : H⁻¹ ≤ reciprocal (u y) := from_height (le_max_left 1 M)
    ((hh y hm).mono fun _ hv => hv.trans (le_max_right _ _))
  refine (Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hH) (hx.trans (le_max_left _ _))
    (neg_nonpos.mpr hA.1.le)).trans_eq ?_
  rw [Real.inv_rpow hH.le,Real.rpow_neg hH.le,inv_inv]

theorem log_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) :
    LogTest u (-γ-2) T ↔ LocallyBounded u T := by
  have ha : -γ-2 ∈ Ioo (0:ℝ) 1 :=
    ⟨by linarith only [hc,hb.exponent.1],by linarith only [S.soft.1]⟩
  refine ⟨?_,regular_log hl ha ht⟩
  rintro ⟨s,hs,M,hm⟩
  by_contra hh
  have he := growth hl ha hs.2 ((detection hl hb hc ht).mpr ⟨ht,hh⟩)
  obtain ⟨n,hn,hn',h⟩ := (hm.and_eventually ((eventually_gt_atTop (0:ℕ)).and
    (he.eventually (eventually_gt_atTop M)))).exists
  have hp : (0:ℝ) < n := by exact_mod_cast hn'
  exact hn.not_gt ((lt_div_iff₀ (by positivity : 0 < (n:ℝ)^(2-(-γ-2)))).mp h)

theorem global_iff (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2) :
    (∀ T > 0, LogTest u (-γ-2) T) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  rw [← LeftPeak.global_iff hl hf hb hg hd hc]
  exact forall_congr' fun t => forall_congr' fun ht => by
    rw [log_at hl hb hc ht,LeftPeak.type_iff hl hb hc ht,not_not]

theorem chaos (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (h : ∀ T > 0, (∀ t ∈ Icc 0 T, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) →
      LogTest u (-γ-2) T) : UniformChaos (particles hf.slice hb.folded S.soft) u :=
  LeftPeak.uniform_chaos hl hf hb hg hd hc fun T ht hp =>
    LeftPeak.regular ((log_at hl hb hc ht).mp (h T ht hp)) _

end PeakSeries
end FengWangKac.Boltzmann.Continuation.Viscosity
