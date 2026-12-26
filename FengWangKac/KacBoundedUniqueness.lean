import FengWangKac.KacRigidity
import FengWangKac.KacPerturbationWeight
import FengWangKac.KacProductExistence
import FengWangKac.Exchangeable

/-!
# Uniqueness of particle solutions bounded on energy sublevels

On each energy sublevel perturb the stationary Maxwellian by the
weighted difference of the two solutions. Rigidity gives equality
there and a countable exhaustion removes the cutoff.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

open KacPerturbation

variable {N : ℕ} {F G : ℝ → Configuration N → ℝ}

theorem EnergyLocallyBounded.unique (bF : EnergyLocallyBounded F) (bG : EnergyLocallyBounded G)
    (hn : 0 < N) (hf : IsWeakKacSolution F) (hg : IsWeakKacSolution G)
    (h₀ : F 0 =ᵐ[volume] G 0) (t : ℝ) (ht : 0 ≤ t) :
    F t =ᵐ[volume] G t := by
  have hR (R : ℕ) : ∀ᵐ V ∂volume, energy V ≤ R → F t V = G t V := by
    obtain ⟨K,hK,hf'⟩ := bF (R+1)
    obtain ⟨B,_,hg'⟩ := bG (R+1)
    have hk : 0 < max K B := hK.trans_le (le_max_left _ _)
    have he : KacEnvelope (perturb (KacPerturbation.weight N R (max K B)) F G) := by
      refine perturb_envelope hk hf hg ?_ ?_
      · intro s hs
        filter_upwards [hf' s hs] with V hV
        exact fun hv => (hV hv).trans (le_max_left _ _)
      · intro s hs
        filter_upwards [hg' s hs] with V hV
        exact fun hv => (hV hv).trans (le_max_right _ _)
    have hw := weak hf hg h₀ (weight_smooth N R (max K B)) (weighted_integrable hk hf)
      (by
        obtain ⟨_,_,_,_,_,_,_,hd,h⟩ := he
        intro s hs
        filter_upwards [h s hs] with V hV
        exact (mul_pos hd (exp_pos _)).le.trans hV.1)
    filter_upwards [he.rigid hn hw (initial _ h₀) t ht] with V hV hv
    unfold perturb at hV
    exact mul_left_cancel₀ (KacPerturbation.weight_pos hk V hv).ne' (by linarith only [hV])
  filter_upwards [ae_all_iff.mpr hR] with V hV
  exact hV ⌈energy V⌉₊ (Nat.le_ceil _)

theorem EnergyLocallyBounded.envelope (bF : EnergyLocallyBounded F) (hn : 0 < N)
    (hF : IsWeakKacSolution F) {a : InitialBounds} {f : Velocity → ℝ}
    (hf : InitialDensity a f) (hi : F 0 =ᵐ[volume] tensorDensity f) : KacEnvelope F := by
  obtain ⟨G,hG,h₀,C,hC,c,hc,D,hD,d,hd,hg⟩ := hf.exists_bounded_kac N
  have he : KacEnvelope G := ⟨C,hC,c,hc,D,hD,d,hd,hg⟩
  refine ⟨C,hC,c,hc,D,hD,d,hd,?_⟩
  intro t ht
  filter_upwards [bF.unique he.energy_bounded hn hF hG (hi.trans (Filter.EventuallyEq.of_eq
    h₀.symm)) t ht, hg t ht] with V hV hb
  rwa [hV]

theorem KacEnvelope.exchangeable (he : KacEnvelope F) (hn : 0 < N)
    (hF : IsWeakKacSolution F) {f : Velocity → ℝ} (hi : F 0 = tensorDensity f)
    (t : ℝ) (ht : 0 ≤ t) : ExchangeableDensity (F t) := by
  intro σ
  have hb : EnergyLocallyBounded (fun s => F s ∘ relabel σ) := by
    obtain ⟨K,hK,hk⟩ := he.bounded
    intro R
    refine ⟨K,hK,?_⟩
    intro s hs
    filter_upwards [(relabel_measurePreserving σ).quasiMeasurePreserving.ae (hk s hs)]
      with V hV
    exact fun _ => hV
  refine (he.energy_bounded.unique hb hn hF (hF.permute σ) ?_ t ht).symm
  filter_upwards with V
  simp only [hi,Function.comp_apply]
  exact (tensorDensity_permute f V σ).symm

end FengWangKac
