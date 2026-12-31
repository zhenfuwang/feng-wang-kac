import FengWangKac.BoltzmannIntegralLossStep

/-! # Uniform smoothing after a fixed waiting time with a bounded moving multiplier -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace IntegralLoss
open Superlevel
open Appendix.Regularized Fisher.LocalCap
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}

theorem iterate (h : Schedule b ν₀ l R 0 B d k p U L M)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : 0 ≤ s) (hr : Ramp b γ u s T H)
    (hc : ∀ y ≥ 0, ∀ K ≥ 0, Bound (u y) γ K → Control (u y) γ R K)
    (hw : ∀ y ≥ 0, Expected volume (Relaxation.weight p (u y)) B) (n : ℕ) :
    Stage u s T d M p H ((2:ℝ)^n) := by
  induction n with
  | zero =>
    intro y hy
    have hy' : s ≤ y := by simpa [start] using hy.1
    simpa only [pow_zero,one_pow,div_one] using
      tail_le_one (hl.density y (hs.trans hy'))
        (mul_pos (level_mem h.base_pos (le_refl (1:ℝ))).1 (hr.positive ⟨hy',hy.2⟩))
  | succ n ih =>
    rw [pow_succ']
    exact step h hl hb hs hr hc hw (one_le_pow₀ one_le_two) ih

theorem bounded (h : Schedule b ν₀ l R 0 B d k p U L M)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : 0 ≤ s) (hr : Ramp b γ u s T H)
    (hc : ∀ y ≥ 0, ∀ K ≥ 0, Bound (u y) γ K → Control (u y) γ R K)
    (hw : ∀ y ≥ 0, Expected volume (Relaxation.weight p (u y)) B)
    (ht : t ∈ Icc (s+d) T) : ∀ᵐ v ∂volume, u t v ≤ 4*M := by
  have hd := h.time
  have ht' : t ∈ Icc s T := ⟨(le_add_of_nonneg_right hd.le).trans ht.1,ht.2⟩
  have hf := hl.density t (hs.trans ht'.1)
  have hM := h.base_pos
  rw [← tail_zero hf (by positivity : 0 < 4*M)]
  apply le_antisymm _ (tail_nn _ _)
  have hp : p ≠ 0 := by rw [h.order]; omega
  have hz : Tendsto (fun n : ℕ => 1 / ((2:ℝ)^n)^p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hp).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)))
  refine ge_of_tendsto' hz (fun n => ?_)
  obtain ⟨ha,hu⟩ := level_mem hM (one_le_pow₀ (one_le_two : (1:ℝ) ≤ 2) (n := n))
  have hh := hr.positive ht'
  have hw' := mul_le_mul hu (hr.range t ht').2 hh.le (by positivity)
  exact (tail_mono hf (mul_pos ha hh)
    (hw'.trans_eq (show 2*M*2 = 4*M by ring))).trans (iterate h hl hb hs hr hc hw n t
      ⟨(sub_le_self _ (by positivity)).trans ht.1,ht.2⟩)

theorem uniform (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hd : 0 < d) :
    ∃ M > (0:ℝ), ∀ s T H, 0 ≤ s → Ramp b γ u s T H →
      ∀ t ∈ Icc (s+d) T, ∀ᵐ v ∂volume, u t v ≤ M := by
  obtain ⟨B₂,_,hh⟩ := hl.moment 2 (by decide)
  let C := 4*(B₂+Fisher.cubicCap f)
  let R := max C 1
  have hu : 1 ≤ R := le_max_right _ _
  have hr : C ≤ R^2 := (le_max_left _ _).trans (le_self_pow₀ hu (by decide))
  have hR := zero_lt_one.trans_le hu
  have hc (y) (hy : 0 ≤ y) (K) (hK : 0 ≤ K) (hm : Bound (u y) γ K) :
      Control (u y) γ R K :=
    ⟨hl.density _ hy,S.soft,hR,hK,hm,_,_,hh _ hy,hl.cubic hy,hr⟩
  obtain ⟨k,p,hk,hp⟩ := Superlevel.choose_order hb.exponent.1
  obtain ⟨B,_,hw⟩ := hl.moment p (by omega)
  obtain ⟨U,L,M,h⟩ := choose_schedule hb.exponent.1 hb.lower_pos hR
    (le_refl (0:ℝ)) hd hk hp b B
  have hM := h.base_pos
  exact ⟨4*M,by positivity,fun _ _ _ hs hg _ => bounded h hl hb hs hg hc hw⟩

end IntegralLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
