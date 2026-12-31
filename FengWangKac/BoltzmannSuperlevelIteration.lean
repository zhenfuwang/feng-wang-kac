import FengWangKac.BoltzmannSuperlevelStep

/-! # Instantaneous boundedness under a uniform potential estimate -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}

theorem Schedule.iterate (h : Schedule b ν₀ l R K B d k p U L M)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : 0 ≤ s) (hc : ∀ y ∈ Icc s T, Control (u y) γ R K)
    (hw : ∀ y ≥ 0, Expected volume (Relaxation.weight p (u y)) B) (n : ℕ) :
    Stage u s T d M p ((2:ℝ)^n) := by
  induction n with
  | zero =>
    intro y hy
    have hy' : s ≤ y := by simpa [start] using hy.1
    simpa only [pow_zero,one_pow,div_one] using
      tail_le_one (hl.density y (hs.trans hy'))
        (level_mem h.base_pos (le_refl (1:ℝ))).1
  | succ n ih =>
    rw [pow_succ']
    exact h.step hl hb hs hc hw (one_le_pow₀ one_le_two) ih

theorem Schedule.bounded (h : Schedule b ν₀ l R K B d k p U L M)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : 0 ≤ s) (hc : ∀ y ∈ Icc s T, Control (u y) γ R K)
    (hw : ∀ y ≥ 0, Expected volume (Relaxation.weight p (u y)) B)
    (ht : t ∈ Icc (s+d) T) : ∀ᵐ v ∂volume, u t v ≤ 2*M := by
  have hd := h.time
  have hf := hl.density t (le_trans (by positivity) ht.1)
  have hM := h.base_pos
  rw [← tail_zero hf (by positivity : 0 < 2*M)]
  apply le_antisymm _ (tail_nn _ _)
  have hp : p ≠ 0 := by rw [h.order]; omega
  have hz : Tendsto (fun n : ℕ => 1 / ((2:ℝ)^n)^p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hp).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)))
  refine ge_of_tendsto' hz (fun n => ?_)
  obtain ⟨ha,hu⟩ := level_mem hM (one_le_pow₀ (one_le_two : (1:ℝ) ≤ 2) (n := n))
  exact (tail_mono hf ha hu).trans (h.iterate hl hb hs hc hw n t
    ⟨(sub_le_self _ (by positivity)).trans ht.1,ht.2⟩)

theorem interior (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : 0 ≤ s) (hd : 0 < d) (hR : 0 < R) (hK : 0 ≤ K)
    (hc : ∀ y ∈ Icc s T, Control (u y) γ R K) :
    ∃ M > (0:ℝ), ∀ t ∈ Icc (s+d) T, ∀ᵐ v ∂volume, u t v ≤ M := by
  obtain ⟨k,p,hk,hp⟩ := choose_order hb.exponent.1
  obtain ⟨B,_,hw⟩ := hl.moment p (by omega)
  obtain ⟨U,L,M,h⟩ := choose_schedule hb.exponent.1 hb.lower_pos hR hK hd hk hp b B
  have hM := h.base_pos
  exact ⟨2*M,by positivity,fun _ => h.bounded hl hb hs hc hw⟩

theorem smoothing (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : 0 ≤ s) (hd : 0 < d) (hK : 0 ≤ K)
    (hc : ∀ y ∈ Icc s T, ∀ v, Expected volume (fun w => ‖w-v‖^γ*u y w) K) :
    ∃ M > (0:ℝ), ∀ t ∈ Icc (s+d) T, ∀ᵐ v ∂volume, u t v ≤ M := by
  obtain ⟨B₂,_,hh⟩ := hl.moment 2 (by decide)
  let C := 4*(B₂+Fisher.cubicCap f)
  let R := max C 1
  have hu : 1 ≤ R := le_max_right _ _
  have hr : C ≤ R^2 := (le_max_left _ _).trans (le_self_pow₀ hu (by decide))
  refine interior hl hb hs hd (zero_lt_one.trans_le hu) hK (fun y hy => ?_)
  have ht := hs.trans hy.1
  exact ⟨hl.density _ ht,S.soft,zero_lt_one.trans_le hu,hK,hc _ hy,
    _,_,hh _ ht,hl.cubic ht,hr⟩

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
