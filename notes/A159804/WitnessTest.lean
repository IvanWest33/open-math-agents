import OMAReductions.R_oeis_a159804_R1

namespace OddSquareGap

/-- The multiple used in the batch coprimality check. Its divisibility by
every integer from 1 to 20000 is checked below. -/
private def multiple : ℕ :=
  0x1024cd97be032efb0f2bdc7f29031f551a68bc9619c2fb33a496fb8f3515eabb7c4a51d587d819c77c10fc8b059c670419714685cdd184da2f1d8cebfe00a1144a5fba854a81294010744d1ba954f722d94ef028a7a0a3cf31333ec56995469af6487ea8b153d4fda1744214f066664f66bb1cf468b3069295eda0558df4c3f9492fd74dc77a1cf255f1cd432924fac537e3ee3e6218a04a18bf248c19046425532abbb702ccca749e68337d755cf3fb136860fbc8973fd213d38a1e01d84e548e7f79682df4de81c70899b2e936f0cf2330e5b03ff2a25cc2c52dfabf6e295c392482b6874a852c1eb2f8559d36f01959d6d98a5ccfb781265003b27eebad7ea954fd9ac04880c17e585a0682424f559090068afde5414c8a0aee214021b2b3f74385d843061c3b1be846bcd3cd89a20fa07c632f5c6f9f0a177016d6e8721d1f72f7665365d0c31844b11a4a20b69e330978e837156fd67c37bf8764965d9f4f39e047c49bebf8e4d11feb429cca153c72cd26aa7680748d105b7f0b6c6a5434c209fa6394d449a91942f91054b82ad691d5d2d9a4c0619a0aaef86c83d35b16556717c382f25e06044145ab408e52656a78e79278b9d024604fb6e93f5b02e14a33a72d297e273243439bc9ac64ae6503d339c6a5f5945704baf693d229fc1946850835ad19bca7480ffa03223ea9ed14b6387bd4f174cd5a05491d6b1c6b111aeff05758e884b8a0ef8898c58e3dca25dd983bf947658a470ddb846660c35516cc334e0a5c5da98a6444a0acf1746a2401c82ed034070adecd371ca9da9daf4590c5c2870ce5374c1827e5d4c420fd237c6a8f8f749cc417b942c802bd1b94db8511d64b22137c19bc27849392b01ecc711c1c7ff96844bb2f33bae1e41fc2fb0c3b3a006aabef10dcd9eee4a3027a6810517c0b47ac61909c51975fcfd18c55cd810d7e535c155087cb3a4c6b3c0d7f45d55fc9e848cf99a23f9d04e4fa9e28b7ab19c7217bcf07d893f566ee0805bcc20e7c11dc427ef2ea7940420cc234d4440ca5e0749e52c917d63ec7306b8f7aaf6323c64671dbe27ba630dd75f49a4623251d0bd504b1e6cdab01d2dbc7c4bf6b95d16a2402df9b4f7d5638860e9d6c34631d26105ad7a622379862e64fd1bd37ab0091279968e683df5a109bc8e74e212aca4a62aa6df9e7c9709bccd708655cc9ed69baec20dab681eab820257df96c71faa3e1f0f2a4a8ae63df4e7f1ad26ec7a90d516f3d7da7040734d018937350fb2285a37689797785a040b91cb30ae7bf7b8cab648020444f207eb9a5d6a28e2ad6588e7e42fdb706f2a87d4487937d0544e2727caf108236a0cb36eade9441a0c7fd45abec2710ffd21c6ad8f0184c07ec6e60f015eeeba7732f28b28bc48b6ae2d65276d610c7905d1ecc067b70cb5e8e4cb26d353689d581143cdd9673aa6fe0539023c02422fc8d58b06513d4a0e5bcea9b46a501a6306e8e9e1f8014b5d55a79bd98249452fe309cfb497ea3abcbf3891e6838c044545af18b1ff399e50f3d61c3124fceaa5156412f6c909cc779e50633c59fd892c9c6c256c1cf202996496c621d00d848b64eb25f7d112d9e78d2e876428940ba7fb9b73df7f0ac11648bd1dac7a1d5950f36958a444c1eaf6db519392840e2285a94e87f8eafbddb7fd27424fc01d157d8bd7090e8e3972b4522d3e6ceb44d6f760c5d4682e681dc909c9cfc71cdb5f002746e6bb207210355229c9582ae43e6057da14310c01b7c8b20780693260ec6c930bede5719ab49c0b0fe998730d7610652d726f01c20ddca60c6ab0b4e089565492e69a1b593d1c728ec02d246645a0559621c4ce57e21257f8aa21dfb38891b3e1e24b2f58400523977cf69830804180ff522925bfa6a9673ea8a410fdc6e2c581d187e2859fac623f7b52f2cd677b9a92347fc76ad1e8e5c75cf2048b8358040cfa5f09c59820b972cc4242232518129413d2a0fba7c3f68e385a1664d0c5dbdc9ecdb6321d2e154326fe0b34533f7cee4cd3b608c357da513604d17387e340c6964d4569a1994049a5e4acc1bcfa5ee97bc48f5c068ba83309a18aa7e9a24ed4563666b641664d37c0cb0124a313cbbf6005d6342438dc19c9f8881590fbea6c06a15cf8b0a02a4cabc0f080b2de7e49a3d6031e8adf690746a412393a44855473d75ecdde1230cec0c659791a9e40c33f5bed71e67513edd1ea14a1fa9523bd15d556e1c5611bc1fa082101752369967876583dd6982c879718ad476022436aa790249d5b62b420543cce24c72ab2a23eb7651611f6bffa9c430086c9876a04c46051c09c35e827567c7737b76f1649c0e2ee64fc8390ebdf972e84a9c306e30696d6d1b14e466c7f580e3d0fb574ba9e3b413ccc024dff7105cc881257a9dec0065f8f8e189acb916cf91834b1f3a8478f25b5c9a1a7da8090258a1f24cc3d1f89c1acfa34c98015532f7a413ea1fd2d8445b435b719a29184bafaa32ae3abaf58fc13da18ce622b6be1f6869717131a3573ecb48faaaa6cdefdda040b1682b4fac176daceaad26018d0634292d55826f2338981361bf3e4f41d1a891dc56df1b3f0619c16d984359efb021006dfbfb1d05bc19c96bfc4bb88f1ac16dced22427cd4e74822c9fdabc0ab982442d3e472e08fac45b263488cc052d34326869c73bed6fc69663570ed6cb3274e675557aca290960e1e4a59d7038ed027de2176292e09e398105043b9b8dda5de6359c8b4873050b67a812b8f8b84cb8a7ee794b551cf4d3b4d25c88b07b9ab88d09ceb20618bed6bfb384915bde218a9a88d27b9f1bcd9f8fe83a2d508c6cc206f2067d41e05134dc0af1b0c3116fc04b8601a5d77e0c883231368024f3712dd7707bb7c38304230449ad5e7876ca8d04e936dc6a318c7078329c82bf991263dd0bb9383b4b21ee1dba8a602ed1aeeb1444dafe5729dab6c8ce19147f923a8c16bfc04e0a539bb2f5e196ba9fca5a2c307bd2998920e10d319812af4599884e6a4ea81ba937019e342651273577d4a12aaa8a3545dace6fb3ad03fc257ed7d9d4b36e7bf14f6d654ee8aebbede67978040df152d906b6aaa23095bc7ee77d4f913cea103ea5132554d22b8c8321f865f275637b775e81814b39c09028d1d8606291ef20f9ad0d910319b6d4fefbda96d6f92a2e32fda8ed327064801bd1e6e541d13f82d27e58f3f432c4e80e42efea3e94f39c073e7136269629872994a601473be5ac9d5d1c626dd77866d83f41c24c7809debe48ea79faa8cf6b54d69d7e214a9907968b31e1e3a358d6c285aedac442181469f494daeb510dfb171fbdedd33e41e2037f1fc11e01512f98b64d334863d8425b280a1d921dbc7a7d475e58e78b0e86a24ad13c1d1bcf4d9e972338a19cb346ea54056831fad8654ff2c3f3ebf5e73a2f479f40643907fef1ed068ff3789322e0444690fc2364fb6de1b9b7de1aef47ddf2556d816c5e51cae4182d9b6c66eae200ca08288ba577b4736c1e632c9612f02c744aebf55fe7810fa83276a2bb4537984e3e9bb2d5ce67319f44b0609457c2a3240c4c8932e88e00fb63a6590fd7897c8b1abe458a2665b9b01a64272bb4a8757805391fee12fbcdc9a56f61201bc5b6b62b3a22b0236dce853bf078d9de091c17629355484284cd02733dba13998e8a3e7fc237fda5c9421860b1555a45e310dc7c264b7762c5e0dc55b3aafef3255ddbbc928c0bc5d1e677763aca018574652d6226c40c23057524583fa870116a6b927188fdf28d028f181f13c70fe0fbed0eb67b2234fec11025f8079526e2adb17c11fbb5fc4ad5a5910a00f85e148295b54e18a2d77a604eb282689c3c0f9abf5c32745b2ed1fa2da2f4ac7112d5d3d08778f7d511b371878c96ee9798a9ee09fe29e3b018191627d9106337a678b50b713e556a8aba95b537b30747a6387a4cea27859f5a84b35cc322baea142e5c984e67007c6338667ef84ccd2a4f5ea8a246d6c9873094ebf68723536e7558914ea9ca80ce4076a0f84e0d45752c2f6315fb41d574196781058f65fc8ede1d39ad2aaf4a85d7148ab186fe866efc499a8c26760a0e08ba2e329436f333ac4af5950ccf08b5c7e01c33634a1fd02bc9802cefe03968629efcc2a798beb11d8706526513ebad8c9697a8101ceb8b7467d2fd7844defc4a747b339cd67adf91db4cea75beedf2a620d07ac5351a0e7746157946a01bb0e04a61881244652743cc4e7bf247bddd9eaa9121d0cf6bdceda5ac524884e57b6111aa9949e4d38b74f2f2236d49b328f121014670e8318bce1c1107c9a6e5046536b4e85ea674370280dd1c23dd1dc0ca480b62971ef13254e1dd57f9321265a309d9708108e76341d0be59f22a26f632d9218c01cd5f67796a9a5f8e9b2fb76f1b3ce444180ad16779fc120559824628e30c6c7eb1d1308e47b8cc6151b55786a60631c2ecdfce297d6a88f65c8e86d366e97aed869a1ed9eedda37d3d34ee9a935d7cd2b3d74953540c253edac09b0c4e596fe9de4562668eeb7fb34c38102146b4716a7a1ade79f4776dc5d90a9f5daae5fb2019fb68f332ef6979692e164d660a144f6a0373a1f2cf6fcbe4c064c2b6c9cad6c5e45b5dbc405059aa8803eedb822528eeae17633a552b8e08643eed7f0e544e648e489abdeeb6f99d0278092581787de8ea3a091c6490efd822b0acf9f57026151f0ddfc80da38bde68c9d5549094565a16ff56d303ef64837fac6fb4da2e0b2445e669f0410a32acb7c4c16239950bfeadf23d9844faa85e6decbbe23dce7302b221abafcc64debda5a80337f6966b14802ce4d8eb593e4d7b7e93e7c40bfe751b909055c90413c52df11cd35e260ad796c84923e00e4351a72bad5597d1070e1f6171b720d92455347125da420ea411b075c276d93061e040d2c98626c27ae24fd1b526c4c944e121261a4e01247ed710c79c6b72c1d143a77136dd6de1e8cd02181ee5c09236b08de8c22fd26cdb386ee63a6f87034f8effec344150fa6e91b32c4219dad032ce8e0bdeb10e05ea440099aee1d80fa07281364ce73898061dc940d48c0a919f4000

private def allOn (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => f a
  | h+1, a => allOn f h a && allOn f h (a+2^h)

private theorem allOn_spec {f : ℕ → Bool} {h a : ℕ} (ok : allOn f h a = true)
    {i : ℕ} (lo : a ≤ i) (hi : i < a+2^h) : f i = true := by
  induction h generalizing a with
  | zero =>
    simp only [pow_zero] at hi
    obtain rfl : i = a := by omega
    exact ok
  | succ h ih =>
    rw [allOn, Bool.and_eq_true] at ok
    rw [pow_succ] at hi
    by_cases small : i < a+2^h
    · exact ih ok.1 lo small
    · exact ih ok.2 (by omega) (by omega)

def OnRange (P : ℕ → Prop) (a b : ℕ) := ∀ i, a ≤ i → i < b → P i

theorem joinRanges {P : ℕ → Prop} {a b c : ℕ}
    (x : OnRange P a b) (y : OnRange P b c) : OnRange P a c := by
  intro i lo hi
  by_cases small : i < b
  · exact x i lo small
  · exact y i (by omega) hi

private theorem factorsBlock (a h : ℕ)
    (ok : allOn (fun i => multiple % i == 0) h a = true) :
    OnRange (fun i => i ∣ multiple) a (a+2^h) := by
  intro i lo hi
  exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp (allOn_spec ok lo hi))

private theorem factors1 : OnRange (fun i => i ∣ multiple) 1 257 :=
  factorsBlock 1 8 (by decide +kernel)

private theorem factors257 : OnRange (fun i => i ∣ multiple) 257 513 :=
  factorsBlock 257 8 (by decide +kernel)

private theorem factors513 : OnRange (fun i => i ∣ multiple) 513 769 :=
  factorsBlock 513 8 (by decide +kernel)

private theorem factors769 : OnRange (fun i => i ∣ multiple) 769 1025 :=
  factorsBlock 769 8 (by decide +kernel)

private theorem factors1025 : OnRange (fun i => i ∣ multiple) 1025 1281 :=
  factorsBlock 1025 8 (by decide +kernel)

private theorem factors1281 : OnRange (fun i => i ∣ multiple) 1281 1537 :=
  factorsBlock 1281 8 (by decide +kernel)

private theorem factors1537 : OnRange (fun i => i ∣ multiple) 1537 1793 :=
  factorsBlock 1537 8 (by decide +kernel)

private theorem factors1793 : OnRange (fun i => i ∣ multiple) 1793 2049 :=
  factorsBlock 1793 8 (by decide +kernel)

private theorem factors2049 : OnRange (fun i => i ∣ multiple) 2049 2305 :=
  factorsBlock 2049 8 (by decide +kernel)

private theorem factors2305 : OnRange (fun i => i ∣ multiple) 2305 2561 :=
  factorsBlock 2305 8 (by decide +kernel)

private theorem factors2561 : OnRange (fun i => i ∣ multiple) 2561 2817 :=
  factorsBlock 2561 8 (by decide +kernel)

private theorem factors2817 : OnRange (fun i => i ∣ multiple) 2817 3073 :=
  factorsBlock 2817 8 (by decide +kernel)

private theorem factors3073 : OnRange (fun i => i ∣ multiple) 3073 3329 :=
  factorsBlock 3073 8 (by decide +kernel)

private theorem factors3329 : OnRange (fun i => i ∣ multiple) 3329 3585 :=
  factorsBlock 3329 8 (by decide +kernel)

private theorem factors3585 : OnRange (fun i => i ∣ multiple) 3585 3841 :=
  factorsBlock 3585 8 (by decide +kernel)

private theorem factors3841 : OnRange (fun i => i ∣ multiple) 3841 4097 :=
  factorsBlock 3841 8 (by decide +kernel)

private theorem factors4097 : OnRange (fun i => i ∣ multiple) 4097 4353 :=
  factorsBlock 4097 8 (by decide +kernel)

private theorem factors4353 : OnRange (fun i => i ∣ multiple) 4353 4609 :=
  factorsBlock 4353 8 (by decide +kernel)

private theorem factors4609 : OnRange (fun i => i ∣ multiple) 4609 4865 :=
  factorsBlock 4609 8 (by decide +kernel)

private theorem factors4865 : OnRange (fun i => i ∣ multiple) 4865 5121 :=
  factorsBlock 4865 8 (by decide +kernel)

private theorem factors5121 : OnRange (fun i => i ∣ multiple) 5121 5377 :=
  factorsBlock 5121 8 (by decide +kernel)

private theorem factors5377 : OnRange (fun i => i ∣ multiple) 5377 5633 :=
  factorsBlock 5377 8 (by decide +kernel)

private theorem factors5633 : OnRange (fun i => i ∣ multiple) 5633 5889 :=
  factorsBlock 5633 8 (by decide +kernel)

private theorem factors5889 : OnRange (fun i => i ∣ multiple) 5889 6145 :=
  factorsBlock 5889 8 (by decide +kernel)

private theorem factors6145 : OnRange (fun i => i ∣ multiple) 6145 6401 :=
  factorsBlock 6145 8 (by decide +kernel)

private theorem factors6401 : OnRange (fun i => i ∣ multiple) 6401 6657 :=
  factorsBlock 6401 8 (by decide +kernel)

private theorem factors6657 : OnRange (fun i => i ∣ multiple) 6657 6913 :=
  factorsBlock 6657 8 (by decide +kernel)

private theorem factors6913 : OnRange (fun i => i ∣ multiple) 6913 7169 :=
  factorsBlock 6913 8 (by decide +kernel)

private theorem factors7169 : OnRange (fun i => i ∣ multiple) 7169 7425 :=
  factorsBlock 7169 8 (by decide +kernel)

private theorem factors7425 : OnRange (fun i => i ∣ multiple) 7425 7681 :=
  factorsBlock 7425 8 (by decide +kernel)

private theorem factors7681 : OnRange (fun i => i ∣ multiple) 7681 7937 :=
  factorsBlock 7681 8 (by decide +kernel)

private theorem factors7937 : OnRange (fun i => i ∣ multiple) 7937 8193 :=
  factorsBlock 7937 8 (by decide +kernel)

private theorem factors8193 : OnRange (fun i => i ∣ multiple) 8193 8449 :=
  factorsBlock 8193 8 (by decide +kernel)

private theorem factors8449 : OnRange (fun i => i ∣ multiple) 8449 8705 :=
  factorsBlock 8449 8 (by decide +kernel)

private theorem factors8705 : OnRange (fun i => i ∣ multiple) 8705 8961 :=
  factorsBlock 8705 8 (by decide +kernel)

private theorem factors8961 : OnRange (fun i => i ∣ multiple) 8961 9217 :=
  factorsBlock 8961 8 (by decide +kernel)

private theorem factors9217 : OnRange (fun i => i ∣ multiple) 9217 9473 :=
  factorsBlock 9217 8 (by decide +kernel)

private theorem factors9473 : OnRange (fun i => i ∣ multiple) 9473 9729 :=
  factorsBlock 9473 8 (by decide +kernel)

private theorem factors9729 : OnRange (fun i => i ∣ multiple) 9729 9985 :=
  factorsBlock 9729 8 (by decide +kernel)

private theorem factors9985 : OnRange (fun i => i ∣ multiple) 9985 10241 :=
  factorsBlock 9985 8 (by decide +kernel)

private theorem factors10241 : OnRange (fun i => i ∣ multiple) 10241 10497 :=
  factorsBlock 10241 8 (by decide +kernel)

private theorem factors10497 : OnRange (fun i => i ∣ multiple) 10497 10753 :=
  factorsBlock 10497 8 (by decide +kernel)

private theorem factors10753 : OnRange (fun i => i ∣ multiple) 10753 11009 :=
  factorsBlock 10753 8 (by decide +kernel)

private theorem factors11009 : OnRange (fun i => i ∣ multiple) 11009 11265 :=
  factorsBlock 11009 8 (by decide +kernel)

private theorem factors11265 : OnRange (fun i => i ∣ multiple) 11265 11521 :=
  factorsBlock 11265 8 (by decide +kernel)

private theorem factors11521 : OnRange (fun i => i ∣ multiple) 11521 11777 :=
  factorsBlock 11521 8 (by decide +kernel)

private theorem factors11777 : OnRange (fun i => i ∣ multiple) 11777 12033 :=
  factorsBlock 11777 8 (by decide +kernel)

private theorem factors12033 : OnRange (fun i => i ∣ multiple) 12033 12289 :=
  factorsBlock 12033 8 (by decide +kernel)

private theorem factors12289 : OnRange (fun i => i ∣ multiple) 12289 12545 :=
  factorsBlock 12289 8 (by decide +kernel)

private theorem factors12545 : OnRange (fun i => i ∣ multiple) 12545 12801 :=
  factorsBlock 12545 8 (by decide +kernel)

private theorem factors12801 : OnRange (fun i => i ∣ multiple) 12801 13057 :=
  factorsBlock 12801 8 (by decide +kernel)

private theorem factors13057 : OnRange (fun i => i ∣ multiple) 13057 13313 :=
  factorsBlock 13057 8 (by decide +kernel)

private theorem factors13313 : OnRange (fun i => i ∣ multiple) 13313 13569 :=
  factorsBlock 13313 8 (by decide +kernel)

private theorem factors13569 : OnRange (fun i => i ∣ multiple) 13569 13825 :=
  factorsBlock 13569 8 (by decide +kernel)

private theorem factors13825 : OnRange (fun i => i ∣ multiple) 13825 14081 :=
  factorsBlock 13825 8 (by decide +kernel)

private theorem factors14081 : OnRange (fun i => i ∣ multiple) 14081 14337 :=
  factorsBlock 14081 8 (by decide +kernel)

private theorem factors14337 : OnRange (fun i => i ∣ multiple) 14337 14593 :=
  factorsBlock 14337 8 (by decide +kernel)

private theorem factors14593 : OnRange (fun i => i ∣ multiple) 14593 14849 :=
  factorsBlock 14593 8 (by decide +kernel)

private theorem factors14849 : OnRange (fun i => i ∣ multiple) 14849 15105 :=
  factorsBlock 14849 8 (by decide +kernel)

private theorem factors15105 : OnRange (fun i => i ∣ multiple) 15105 15361 :=
  factorsBlock 15105 8 (by decide +kernel)

private theorem factors15361 : OnRange (fun i => i ∣ multiple) 15361 15617 :=
  factorsBlock 15361 8 (by decide +kernel)

private theorem factors15617 : OnRange (fun i => i ∣ multiple) 15617 15873 :=
  factorsBlock 15617 8 (by decide +kernel)

private theorem factors15873 : OnRange (fun i => i ∣ multiple) 15873 16129 :=
  factorsBlock 15873 8 (by decide +kernel)

private theorem factors16129 : OnRange (fun i => i ∣ multiple) 16129 16385 :=
  factorsBlock 16129 8 (by decide +kernel)

private theorem factors16385 : OnRange (fun i => i ∣ multiple) 16385 16641 :=
  factorsBlock 16385 8 (by decide +kernel)

private theorem factors16641 : OnRange (fun i => i ∣ multiple) 16641 16897 :=
  factorsBlock 16641 8 (by decide +kernel)

private theorem factors16897 : OnRange (fun i => i ∣ multiple) 16897 17153 :=
  factorsBlock 16897 8 (by decide +kernel)

private theorem factors17153 : OnRange (fun i => i ∣ multiple) 17153 17409 :=
  factorsBlock 17153 8 (by decide +kernel)

private theorem factors17409 : OnRange (fun i => i ∣ multiple) 17409 17665 :=
  factorsBlock 17409 8 (by decide +kernel)

private theorem factors17665 : OnRange (fun i => i ∣ multiple) 17665 17921 :=
  factorsBlock 17665 8 (by decide +kernel)

private theorem factors17921 : OnRange (fun i => i ∣ multiple) 17921 18177 :=
  factorsBlock 17921 8 (by decide +kernel)

private theorem factors18177 : OnRange (fun i => i ∣ multiple) 18177 18433 :=
  factorsBlock 18177 8 (by decide +kernel)

private theorem factors18433 : OnRange (fun i => i ∣ multiple) 18433 18689 :=
  factorsBlock 18433 8 (by decide +kernel)

private theorem factors18689 : OnRange (fun i => i ∣ multiple) 18689 18945 :=
  factorsBlock 18689 8 (by decide +kernel)

private theorem factors18945 : OnRange (fun i => i ∣ multiple) 18945 19201 :=
  factorsBlock 18945 8 (by decide +kernel)

private theorem factors19201 : OnRange (fun i => i ∣ multiple) 19201 19457 :=
  factorsBlock 19201 8 (by decide +kernel)

private theorem factors19457 : OnRange (fun i => i ∣ multiple) 19457 19713 :=
  factorsBlock 19457 8 (by decide +kernel)

private theorem factors19713 : OnRange (fun i => i ∣ multiple) 19713 19969 :=
  factorsBlock 19713 8 (by decide +kernel)

private theorem factors19969 : OnRange (fun i => i ∣ multiple) 19969 20001 :=
  factorsBlock 19969 5 (by decide +kernel)

private theorem allFactors : OnRange (fun i => i ∣ multiple) 1 20001 :=
  (joinRanges (joinRanges (joinRanges (joinRanges (joinRanges (joinRanges factors1 factors257) (joinRanges factors513 factors769)) (joinRanges (joinRanges factors1025 factors1281) (joinRanges factors1537 (joinRanges factors1793 factors2049)))) (joinRanges (joinRanges (joinRanges factors2305 factors2561) (joinRanges factors2817 (joinRanges factors3073 factors3329))) (joinRanges (joinRanges factors3585 factors3841) (joinRanges factors4097 (joinRanges factors4353 factors4609))))) (joinRanges (joinRanges (joinRanges (joinRanges factors4865 factors5121) (joinRanges factors5377 (joinRanges factors5633 factors5889))) (joinRanges (joinRanges factors6145 factors6401) (joinRanges factors6657 (joinRanges factors6913 factors7169)))) (joinRanges (joinRanges (joinRanges factors7425 factors7681) (joinRanges factors7937 (joinRanges factors8193 factors8449))) (joinRanges (joinRanges factors8705 factors8961) (joinRanges factors9217 (joinRanges factors9473 factors9729)))))) (joinRanges (joinRanges (joinRanges (joinRanges (joinRanges factors9985 factors10241) (joinRanges factors10497 (joinRanges factors10753 factors11009))) (joinRanges (joinRanges factors11265 factors11521) (joinRanges factors11777 (joinRanges factors12033 factors12289)))) (joinRanges (joinRanges (joinRanges factors12545 factors12801) (joinRanges factors13057 (joinRanges factors13313 factors13569))) (joinRanges (joinRanges factors13825 factors14081) (joinRanges factors14337 (joinRanges factors14593 factors14849))))) (joinRanges (joinRanges (joinRanges (joinRanges factors15105 factors15361) (joinRanges factors15617 (joinRanges factors15873 factors16129))) (joinRanges (joinRanges factors16385 factors16641) (joinRanges factors16897 (joinRanges factors17153 factors17409)))) (joinRanges (joinRanges (joinRanges factors17665 factors17921) (joinRanges factors18177 (joinRanges factors18433 factors18689))) (joinRanges (joinRanges factors18945 factors19201) (joinRanges factors19457 (joinRanges factors19713 factors19969)))))))

private def primeTest (q : ℕ) : Bool :=
  if q ≤ 142 then decide q.Prime
  else if q ≤ 20000 then q.gcd (Nat.factorialBinarySplitting 142) == 1
  else decide (q ≤ 400000000 ∧ q.gcd multiple = 1)

private theorem prime_of_test {q : ℕ} (h : primeTest q = true) : q.Prime := by
  unfold primeTest at h
  split at h
  · exact of_decide_eq_true h
  split at h
  · have cop := beq_iff_eq.mp h
    rw [← Nat.factorial_eq_factorialBinarySplitting] at cop
    by_contra bad
    have p := Nat.minFac_prime (n:=q) (by omega)
    have sq := Nat.minFac_sq_le_self (n:=q) (by omega) bad
    have small : q.minFac ≤ 142 := by
      by_contra! big
      nlinarith [Nat.mul_le_mul big big]
    have dv := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial p.pos small)
    rw [cop] at dv
    exact p.not_dvd_one dv
  · obtain ⟨upper, cop⟩ := of_decide_eq_true h
    by_contra bad
    have p := Nat.minFac_prime (n:=q) (by omega)
    have sq := Nat.minFac_sq_le_self (n:=q) (by omega) bad
    have small : q.minFac ≤ 20000 := by
      by_contra! big
      nlinarith [Nat.mul_le_mul big big]
    have dv := Nat.dvd_gcd (Nat.minFac_dvd q) (allFactors _ p.pos (by omega))
    rw [cop] at dv
    exact p.not_dvd_one dv

/-- A prime at distance at most 136 above the odd square and inside A159804's interval. -/
def HasWitness (n : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ (2*n-1)^2 < q ∧ q ≤ (2*n-1)^2+136 ∧ q+(2*n-1) < (2*n)^2

private def checkWitness (n q : ℕ) : Bool :=
  let x := 2*n-1
  primeTest q && decide (x^2 < q ∧ q ≤ x^2+136 ∧ q+x < (2*n)^2)

private def checkRows : ℕ → List ℕ → Bool
  | _, [] => true
  | n, q::rest => checkWitness n q && checkRows (n+1) rest

theorem ofRows (a : ℕ) (rows : List ℕ) (ok : checkRows a rows = true) :
    OnRange HasWitness a (a+rows.length) := by
  induction rows generalizing a with
  | nil => intro n lo hi; simp at hi; omega
  | cons q rows ih =>
    simp only [checkRows, Bool.and_eq_true] at ok
    intro n lo hi
    by_cases eq : n = a
    · subst n
      obtain ⟨first, rest⟩ := ok
      simp only [checkWitness, Bool.and_eq_true, decide_eq_true_eq] at first
      exact ⟨q, prime_of_test first.1, first.2⟩
    · apply ih (a+1) ok.2 n (by omega)
      simp only [List.length_cons] at hi
      omega

end OddSquareGap
